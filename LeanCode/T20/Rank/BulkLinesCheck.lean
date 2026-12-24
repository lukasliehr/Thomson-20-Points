import T20.Rank.BulkLinesSound
import T20.Independent12.Aligned
namespace T20.Rank.Bulk.Block
open FaceControl FaceBanks FaceBanks.Aligned Faces Tile Routing FaceTile
noncomputable section
set_option maxRecDepth 90000
set_option maxHeartbeats 1200000
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k = k v := rfl

def trial (d : Part) (z : Col → ℤ) (r : ℕ) :=
  decide (eleven (fun k => |z k|) ≤12*(2:ℤ)^28) && Scatter.smallRow r &&
    Pair.forceInt ((2^70*flags d)+6*(eleven (fun k => FaceGuarded.product (z k) (constants d k))-
      (6*2^26-eleven (fun k => min 0 (z k)))*flags d)-262144*
      (FaceRoot.Control.low*Aligned.packed r false+FaceRoot.Control.high*Aligned.packed r true))
      (fun v => FaceMask.passed v (flags d).toNat)
theorem trial_eq (d z r) : trial d z r = test d z r := by
  simp only [trial,test,eleven_eq,Aligned.packed_eq]

def one (z : Col → ℤ) (w : Nat) (d : Part) :=
  CAP.frcN (row w d) (fun r => trial d z r)

def line (depth raw : Nat) (z : Col → ℤ) :=
  CAP.frcN raw fun w =>
  freeze z fun g =>
    one g w 0 && one g w 1 && one g w 2 && one g w 3 &&
    (Nat.ble depth 3 || (one g w 4 && one g w 5))

theorem line_ok {h raw : Nat} {z : Col → ℤ} (ok : line h raw z = true) (d : Part)
    (hd : d.val ≤ 3 ∨ 4 ≤ h) : test d z (row raw d) = true := by
  simp only [line,frcE,freeze_eq,one,trial_eq,Bool.and_eq_true_iff,Bool.or_eq_true_iff,
    Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,rest⟩ := ok
  fin_cases d
  · exact a
  · exact b
  · exact c
  · exact e
  · exact (rest.resolve_left (by norm_num at hd;omega)).1
  · exact (rest.resolve_left (by norm_num at hd;omega)).2

def edgeLine (u : Nat) (e : Edge) (side : Fin 2) (p : Fin 7 → ℤ) :=
  Fin.append p (fun j : Fin 4 =>
    (if side = 0 then (-1:ℤ) else 1)*FacePilot.signed u 32 (520+4*e.val+j.val))

def edgeTest (g : Fin 2) (u raw depth width : Nat) (e : Edge) :=
  CAP.frcN (left g e) fun i => CAP.frcN (right g e) fun j =>
  Rank.packG (Rank.g u i j) fun p =>
    line depth (CAP.slot width raw (2*e.val)) (edgeLine u e 0 p) &&
    line depth (CAP.slot width raw (2*e.val+1)) (edgeLine u e 1 p)

def all (r : Tile.R) (raw : Nat) :=
  CAP.frcN (matrixFor r) fun u =>
  CAP.frcN raw fun w =>
  CAP.frcN (lineDepth r) fun h =>
  CAP.frcN (128*usedWidth r) fun n =>
  FaceEnum.all (edgeTest (Tile.graph r) u w h n)

theorem edge_ok {r : Tile.R} {w : Nat} (ok : all r w = true) (e : Edge) (side : Fin 2) :
    line (lineDepth r) (CAP.slot (128*usedWidth r) w (2*e.val+side.val))
      (edgeLine (matrixFor r) e side (Tile.primary r e)) = true := by
  simp only [all,frcE,FaceEnum.all_spec] at ok
  specialize ok e
  simp only [edgeTest,frcE,Rank.packG_eq,Bool.and_eq_true_iff] at ok
  fin_cases side
  · exact ok.1
  · exact ok.2

theorem checked {r : Tile.R} {w : Nat} (ok : all r w = true) (f : Fin 36) (l : Scale) (i : Index)
    (hl : l.val ≤ lineDepth r) (a : Tile.A) :
    checkLine (knotOf l i a) (Tile.coefficients r f a)
      (Sliced.field (row (CAP.slot (128*usedWidth r) w (occurrence r f a))
        (pickPart l (indices l i a))) (indices l i a%64)) = true := by
  have e := edge_ok ok (Tile.pick r f a) (Faces.sign (Tile.graph r) (corner36 f a))
  have loc := locations l (i a)
  have testRow := line_ok e (pickPart l (indices l i a))
    (by rcases loc.2 with p | p; exact Or.inl p; exact Or.inr (by omega))
  have h := controls testRow loc.1
  unfold knotOf
  rw [← knots l (i a)]
  exact h

#print axioms checked
end
end T20.Rank.Bulk.Block
