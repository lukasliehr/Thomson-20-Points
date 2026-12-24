import T20.Rank.BulkLinesPlus
namespace T20.Rank.Bulk.Block
open FaceControl FaceBanks Faces Tile Routing FaceTile
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k = k v := rfl

def stratum (h w : Nat) (z : Col → ℤ) :=
  CAP.frcN w fun raw => freeze z (fun g => merged raw (Nat.blt 3 h) g)

def mergedEdge (g : Fin 2) (u raw depth width : Nat) (e : Edge) :=
  CAP.frcN (left g e) fun i => CAP.frcN (right g e) fun j =>
  Rank.packG (Rank.g u i j) fun p =>
    stratum depth (CAP.slot width raw (2*e.val)) (edgeLine u e 0 p) &&
    stratum depth (CAP.slot width raw (2*e.val+1)) (edgeLine u e 1 p)

def mergedAll (r : Tile.R) (raw : Nat) :=
  CAP.frcN (matrixFor r) fun u =>
  CAP.frcN raw fun w =>
  CAP.frcN (lineDepth r) fun h =>
  CAP.frcN (128*usedWidth r) fun n =>
  FaceEnum.all (mergedEdge (Tile.graph r) u w h n)

theorem scope_at {r : Tile.R} {w : Nat} (ok : mergedAll r w = true) (e : Edge) (side : Fin 2) :
    stratum (lineDepth r) (CAP.slot (128*usedWidth r) w (2*e.val+side.val))
      (edgeLine (matrixFor r) e side (Tile.primary r e)) = true := by
  simp only [mergedAll,frcE,FaceEnum.all_spec] at ok
  specialize ok e
  simp only [mergedEdge,frcE,Rank.packG_eq,Bool.and_eq_true_iff] at ok
  fin_cases side
  · exact ok.1
  · exact ok.2

theorem proof {r : Tile.R} (ok : mergedAll r (Words.record r.val) = true) : Entry r := by
  intro f l i hl a
  have e := scope_at ok (Tile.pick r f a) (Faces.sign (Tile.graph r) (corner36 f a))
  simp only [stratum,frcE,freeze_eq] at e
  have loc := locations l (i a)
  have q := merged_ok e (pickPart l (indices l i a))
    (by rcases loc.2 with p | p; exact Or.inl p; exact Or.inr (Nat.blt_eq.mpr (by omega)))
  have h := q _ loc.1
  unfold knotOf
  rw [← knots l (i a)]
  exact h

theorem mergedSingleton (a : Nat) (ok : mergedAll (Fin.ofNat 1169 a) (Words.record a) = true) :
    Covers a (a+1) := by
  intro r lo hi
  have e : a = r.val := by omega
  have h : Fin.ofNat 1169 a = r := Fin.ext ((Nat.mod_eq_of_lt (show a < 1169 by omega)).trans e)
  rw [h,e] at ok
  exact proof ok
#print axioms mergedSingleton
end
end T20.Rank.Bulk.Block
