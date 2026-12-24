import T20.Chamber.MoveLines
import T20.Rank.BulkLinesTight

namespace T20.Chamber.Move.Local
open T20.Rank.Bulk.Block
open FaceBinning FaceTile
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

private theorem force {α} (v : Nat) (f : Nat → α) : CAP.frcN v f = f v := rfl

def verifyEdge (g : Fin 2) (u raw : Nat) (e : Faces.Edge) :=
  CAP.frcN (Move.left g e) fun i => CAP.frcN (Move.right g e) fun j =>
    Rank.packG (Rank.g u i j) fun p =>
      linear 3 (CAP.slot (128*120) raw (2*e.val)) (edgeLine u e 0 p) &&
      linear 3 (CAP.slot (128*120) raw (2*e.val+1)) (edgeLine u e 1 p)

def verify (r : Id) (raw : Nat) :=
  CAP.frcN (matrixFor r) fun u => CAP.frcN raw fun w =>
  FaceEnum.all (verifyEdge (Tile.graph r) u w)

theorem atEdge {r : Id} {w : Nat} (ok : verify r w = true) (e : Faces.Edge) (side : Fin 2) :
    stratum 3 (CAP.slot (128*120) w (2*e.val+side.val))
      (edgeLine (matrixFor r) e side (Tile.primary r e)) = true := by
  simp only [verify,force,FaceEnum.all_spec] at ok
  specialize ok e
  simp only [verifyEdge,force,Rank.packG_eq,linear_eq,Bool.and_eq_true_iff] at ok
  fin_cases side
  · exact ok.1
  · exact ok.2

def Entry (r : Id) :=
  ∀ (f : Fin 36) (l : Level) (i : Tile.Index) (a : Tile.A),
    Rank.Tile.checkLine (Rank.Tile.knotOf l.castSucc i a) (Tile.coefficients r f a)
      (Rank.Bulk.endpoints l.castSucc (lines r f l) i a) = true

theorem correct {r : Id} (ok : verify r (Data.read r.val) = true) : Entry r := by
  intro f l i a
  have e := atEdge ok (Tile.pick r f a) (Faces.sign (Tile.graph r) (corner36 f a))
  simp only [stratum,force,freeze_eq] at e
  have loc := locations l.castSucc (i a)
  have q := merged_ok e (pickPart l.castSucc (Rank.Tile.indices l.castSucc i a))
    (by rcases loc.2 with p | p; exact Or.inl p; simp at p; omega)
  have h := q _ loc.1
  unfold Rank.Tile.knotOf
  rw [← knots l.castSucc (i a)]
  exact h

def Covers (a b : ℕ) := ∀ r : Id, a ≤ r.val → r.val < b → Entry r

theorem Covers.join {a b c : ℕ} (x : Covers a b) (y : Covers b c) : Covers a c :=
  fun r lo hi => (lt_or_ge r.val b).elim (x r lo) (fun h => y r h hi)

theorem single (a : Nat) (ok : verify (Fin.ofNat 263 a) (Data.read a) = true) :
    Covers a (a+1) := by
  intro r lo hi
  have e : a = r.val := by omega
  have h : Fin.ofNat 263 a = r := Fin.ext ((Nat.mod_eq_of_lt (show a < 263 by omega)).trans e)
  rw [h,e] at ok
  exact correct ok

#print axioms single
end
end T20.Chamber.Move.Local
