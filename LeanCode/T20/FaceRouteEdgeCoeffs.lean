import T20.FaceRouteWords
import T20.FaceControlColumns
import T20.FaceTilePhysicalLines
namespace T20.FaceRoute
open Finset FaceGraph FaceWordBinding Pair.Accounting
noncomputable section
def eAt (c : LocalCase) (f : Facet) (a : Axis) := edgeAt (mesh c) f a
def pairAt (c : LocalCase) (f : Facet) (a : Axis) := edgeRank (certified c) (eAt c f a)
def zVal (c : LocalCase) (f : Facet) (a : Axis) (k : Fin 11) := FaceTile.originals (rawSeed c) f a k.val

theorem pairAt_eq (c : LocalCase) (f : Facet) (a : Axis) : FaceTile.pairId (rawSeed c) f a=(pairAt c f a).val := by
  unfold FaceTile.pairId;dsimp only
  rw [show (a.val+1)%3=(a+1).val from rfl,show (a.val+2)%3=(a+2).val from rfl,face_vertices,face_vertices]
  have occ := (at_occ (certified c) (oAt f a)).2.2.2
  have coords : (oAt f a).val/3=f.val ∧ (oAt f a).val%3=a.val := by dsimp [oAt]; omega
  rw [coords.1,coords.2] at occ
  rw [vindex (certified c),vindex (certified c)]
  change Pair.rankOf (min (vertex (mesh c) f ((a.val+1)%3)) (vertex (mesh c) f ((a.val+2)%3)))
    (max (vertex (mesh c) f ((a.val+1)%3)) (vertex (mesh c) f ((a.val+2)%3))) = _
  rw [← occ.1,←occ.2]
  change _=Pair.rankOf (left (mesh c) (eAt c f a).val) (right (mesh c) (eAt c f a).val)
  have id : (eAt c f a).val=edge (mesh c) (oAt f a) := (geomValues (certified c) 0 _).1
  rw [id]

private theorem dotEq (c : LocalCase) (i j : Fin 20) (n start : Nat) (small : start+n≤25) :
    Pair.dotRows ((rawSeed c).root >>> 16) (degree c+1) i j n start = Pair.dotRows (gramBits c) (degree c+1) i j n start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Pair.dotRows]; rw [raw_gram c (show 20*start+i.val<500 by omega),raw_gram c (show 20*start+j.val<500 by omega),
      ih (start+1) (by omega)]
private theorem rankMatch : ∀ k : Fin 6, FacePilot.ranks.getD k.val 0 = rowOff k ∧
    FacePilot.ranks.getD (k.val+1) 0-rowOff k=rowRank k ∧ rowOff k+rowRank k ≤25 := by decide +kernel
theorem radialCoeff (c : LocalCase) (f : Facet) (a : Axis) (k : Fin 6) :
    zVal c f a (k.succ.castAdd 4) = FaceQueue.Prices.coeff (gramBits c) (degree c) (pairAt c f a) k := by
  let h := pairAt c f a
  simp only [zVal,FaceTile.originals,Fin.val_castAdd,Fin.val_succ,Nat.succ_ne_zero,if_false,
    if_pos (by omega : k.val+1<7),Nat.add_sub_cancel,seed_degree,pairAt_eq,(rankMatch k).1,(rankMatch k).2.1,FaceQueue.Prices.coeff,FaceQueue.Prices.grad]
  exact congrArg (fun t : ℤ => t*((1:ℤ) <<< (2*(21-degree c)))/16384) (dotEq c (FaceLeaf0.firstV h) (FaceLeaf0.secondV h) _ _ (rankMatch k).2.2)

theorem transferCoeff (c : LocalCase) (f : Facet) (a : Axis) (k : Fin 4) :
    zVal c f a (Fin.natAdd 7 k) = (if signId (mesh c) (oAt f a)=0 then -1 else 1) *
    FaceTile.weight (rawSeed c) (520+4*(eAt c f a).val+k.val) := by
  have n7 : (Fin.natAdd 7 k : Fin 11).val = 7+k.val := rfl
  simp only [zVal,FaceTile.originals,n7,if_neg (by omega : 7+k.val≠0),if_neg (by omega : ¬7+k.val<7),face_edge,face_sign]
  have sg : ((signId (mesh c) (oAt f a)).val=0) ↔ signId (mesh c) (oAt f a)=0 := ⟨fun e => Fin.ext e,fun e => e ▸ rfl⟩
  have idx : 520+4*(edgeAt (mesh c) f a).val+(7+k.val)-7 = 520+4*(eAt c f a).val+k.val := by unfold eAt; omega
  rw [idx]
  by_cases e : signId (mesh c) (oAt f a)=0
  · simp only [if_pos e,if_pos (sg.mpr e)]
  · simp only [if_neg e,if_neg (fun h => e (sg.mp h))]
#print axioms radialCoeff
end
end T20.FaceRoute
