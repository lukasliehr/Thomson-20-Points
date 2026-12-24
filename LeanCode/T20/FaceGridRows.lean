import T20.FaceGridPhysical
import T20.FaceTileWindow
namespace T20.FaceSparse
open FaceTile Finset
noncomputable section
def rowSlice (n raw j : Nat) := window raw 32 (j*(n+1)*16) ((n+1)*16)
def RowBinding {n} (N : Fin (n+1) → Nat) (rows : Fin (n+1) → Nat → Nat) := ∀ i j : Fin (n+1),rowSlice n (N i) j.val=rows i j.val
theorem bound_word {n} (N : Fin (n+1) → Nat) (rows : Fin (n+1) → Nat → Nat) (ok : RowBinding N rows) (i j k : Fin (n+1)) (w : Fin 16) :
    Support8.readI32 (N i) ((j.val*(n+1)+k.val)*16+w.val) =
    Support8.readI32 (rows i j.val) (k.val*16+w.val) := by
  rw [←ok,←FaceLeaf0.signed32,←FaceLeaf0.signed32,rowSlice,FaceLeaf0.signed32]
  have bound : k.val*16+w.val < (n+1)*16 := by omega
  rw [window_signed _ _ _ _ bound]
  have eq : j.val*(n+1)*16+(k.val*16+w.val)=(j.val*(n+1)+k.val)*16+w.val := by ring
  rw [eq,FaceLeaf0.signed32]
private theorem rawAngle {m i j k row} (valid : GridAngle.actualBounds m i j k row) (a : Axis) :
    Support8.readI32 row (k*16+a.val)=(GridAngle.angularWord row k a.val:ℤ) := by
  have small {u : Nat} {c : ℝ} (h : (u:ℝ)/GridAngle.S < Real.arccos c) : u<2^31 := by
    have p := (Real.arccos_le_pi c).trans Real.pi_lt_four.le
    unfold GridAngle.S at h
    have t : (u:ℝ) < (2:ℝ)^31 := by linarith only [h,p]
    exact_mod_cast t
  obtain ⟨h0,h1,h2⟩ := valid
  have b : GridAngle.angularWord row k a.val < 2^31 := by
    fin_cases a
    · exact small h0.1
    · exact small h1.1
    · exact small h2.1
  unfold Support8.readI32 GridAngle.angularWord
  unfold GridAngle.angularWord at b
  rw [Nat.mul_comm k 16,if_pos b]
theorem cert_rows {m} [NeZero (4*m)] (N : FineCells.Node m → Nat) (E : FineCells.C m → Nat)
    (rows : FineCells.Node m → Nat → Nat) (agree : RowBinding N rows) (allNodes : ∀ x y z : FineCells.Node m,
      GridAngle.actualBounds m x.val y.val z.val (rows x y.val))
    (x y z : FineCells.C m) (c : Corner) :
    tableN (fromPlanes (4*m) N E) x y z c 3 = FineCells.supAt rows x y z c ∧
    ∀ a : Axis,tableN (fromPlanes (4*m) N E) x y z c a.val=FineCells.wordAt rows x y z a c := by
  let X := FineCells.sub x (c.val.testBit 0);let Y := FineCells.sub y (c.val.testBit 1);let Z := FineCells.sub z (c.val.testBit 2)
  have bind (w : Fin 16) := bound_word _ _ agree X Y Z w
  constructor
  · rw [decodeNode]; exact bind 3
  · intro a; rw [decodeNode]
    exact (bind ⟨a.val,by omega⟩).trans (rawAngle (allNodes X Y Z) a)
end
end T20.FaceSparse
