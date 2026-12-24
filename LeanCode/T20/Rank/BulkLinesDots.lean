import T20.Rank.BulkLinesVector

namespace T20.Rank.Bulk.Block
open Faces Tile
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 120000
set_option Elab.async false

private theorem force {α} (v : Nat) (k : Nat → α) : CAP.frcN v k = k v := rfl

def signed32 (u i : Nat) :=
  CAP.frcN (Nat.land (Nat.shiftRight u (Nat.mul i 32)) 4294967295) fun q =>
  if Nat.blt q 2147483648 then (q:ℤ) else (q:ℤ) - 4294967296

theorem signed32_eq (u i : Nat) : signed32 u i = FacePilot.signed u 32 i := by
  have e : Nat.land (Nat.shiftRight u (Nat.mul i 32)) 4294967295 = FacePilot.slot u 32 i :=
    Nat.and_two_pow_sub_one_eq_mod _ 32
  simp only [signed32,force,e,Nat.blt_eq]
  rfl

def vectorG (u i j : Nat) : Fin 7 → ℤ :=
  ![(2:ℤ)^28,
    (0 + signed32 u (Nat.add 0 i)*signed32 u (Nat.add 0 j) + signed32 u (Nat.add 20 i)*signed32 u (Nat.add 20 j) + signed32 u (Nat.add 40 i)*signed32 u (Nat.add 40 j) + signed32 u (Nat.add 60 i)*signed32 u (Nat.add 60 j) + signed32 u (Nat.add 80 i)*signed32 u (Nat.add 80 j) + signed32 u (Nat.add 100 i)*signed32 u (Nat.add 100 j) + signed32 u (Nat.add 120 i)*signed32 u (Nat.add 120 j) + signed32 u (Nat.add 140 i)*signed32 u (Nat.add 140 j) + signed32 u (Nat.add 160 i)*signed32 u (Nat.add 160 j))/16384,
    (0 + signed32 u (Nat.add 180 i)*signed32 u (Nat.add 180 j) + signed32 u (Nat.add 200 i)*signed32 u (Nat.add 200 j) + signed32 u (Nat.add 220 i)*signed32 u (Nat.add 220 j))/16384,
    (0 + signed32 u (Nat.add 240 i)*signed32 u (Nat.add 240 j) + signed32 u (Nat.add 260 i)*signed32 u (Nat.add 260 j) + signed32 u (Nat.add 280 i)*signed32 u (Nat.add 280 j) + signed32 u (Nat.add 300 i)*signed32 u (Nat.add 300 j))/16384,
    (0 + signed32 u (Nat.add 320 i)*signed32 u (Nat.add 320 j) + signed32 u (Nat.add 340 i)*signed32 u (Nat.add 340 j) + signed32 u (Nat.add 360 i)*signed32 u (Nat.add 360 j))/16384,
    (0 + signed32 u (Nat.add 380 i)*signed32 u (Nat.add 380 j) + signed32 u (Nat.add 400 i)*signed32 u (Nat.add 400 j))/16384,
    (0 + signed32 u (Nat.add 420 i)*signed32 u (Nat.add 420 j) + signed32 u (Nat.add 440 i)*signed32 u (Nat.add 440 j) + signed32 u (Nat.add 460 i)*signed32 u (Nat.add 460 j) + signed32 u (Nat.add 480 i)*signed32 u (Nat.add 480 j))/16384]

theorem vectorG_eq (u i j : Nat) : vectorG u i j = Rank.g u i j := by
  unfold vectorG
  simp only [signed32_eq]
  funext k; fin_cases k <;> rfl

def wideEdge (g : Fin 2) (u raw depth width : Nat) (e : Edge) :=
  CAP.frcN (left g e) fun i => CAP.frcN (right g e) fun j =>
  Rank.packG (vectorG u i j) fun p =>
    vecLine depth (CAP.slot width raw (2*e.val)) (edgeLine u e 0 p) &&
    vecLine depth (CAP.slot width raw (2*e.val+1)) (edgeLine u e 1 p)

def wideAll (r : Tile.R) (raw : Nat) :=
  CAP.frcN (matrixFor r) fun u =>
  CAP.frcN raw fun w =>
  CAP.frcN (lineDepth r) fun h =>
  CAP.frcN (128*usedWidth r) fun n =>
  FaceEnum.all (wideEdge (Tile.graph r) u w h n)




theorem wideEdge_eq (g u raw h n e) : wideEdge g u raw h n e = vecEdge g u raw h n e := by
  simp only [wideEdge,vecEdge,vectorG_eq]

theorem wideAll_eq (r raw) : wideAll r raw = all r raw := by
  rw [← vecAll_eq]
  simp only [wideAll,vecAll,show wideEdge=vecEdge from funext fun g => funext fun u => funext fun raw =>
    funext fun h => funext fun n => funext fun e => wideEdge_eq g u raw h n e]
#print axioms wideAll_eq
end
end T20.Rank.Bulk.Block
