import T20.FaceFast.Check
namespace T20.FaceWide.Fast
open FaceTile FaceSparse FacePlan Routing
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
def tile (p : Panel) (bank : Plane.Bank p) (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (r dir : Nat) (atY : Nat) :=
  let t := pos p atY
  CAP.frcN (tileOffset dir p.d t) fun off =>
    if off=0 then true else CAP.frcN (nGroups r off) fun count =>
    if count=0 then true else
    let tail := tag r off (count-1)
    if tail<2 then !(List.range count).any (fun j => decide (2≤tag r off j)) else
      FaceRoot.packGroups (localRates r off) fun gs => Sliced.cache3 (fun a => bytes lines (16*Sliced.rowStart s f a (8 <<< p.d) t) 128) fun ls =>
        calculate (physicalFace s lines bound f (8 <<< p.d) t) ls (bank.data atY) gs
theorem tile_sound (p : Panel) (bank : Plane.Bank p) (s l b f r dir k)
    (h : tile p bank s l b f r dir k=true) : Plane.tile p bank s l b f r dir k=true := by
  simp only [tile,Plane.tile,frcE,Sliced.withFace,FaceRoot.packGroups_eq] at h ⊢
  generalize eqo : tileOffset dir p.d (pos p k)=off at h ⊢
  by_cases z : off=0
  · simp only [if_pos z]
  by_cases missing : nGroups r off=0
  · simp only [if_neg z,if_pos missing]
  by_cases empty : tag r off (nGroups r off-1)<2
  · simpa only [if_neg z,if_neg missing,if_pos empty] using h
  simp only [if_neg z,if_neg missing,if_neg empty] at h ⊢
  simp only [Sliced.cache3,frcE] at h ⊢
  exact calculate_ok h

def page (p : FaceSparse.Page) (panel : Panel) (bank : Plane.Bank panel) (i : Nat) :=
  let s := seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top => CAP.frcN (leafLines p i) fun ls =>
  let s' := {s with root:=u,topology:=top}
  FaceEnum.all fun f : Fin 36 =>
    if depth s'<panel.d then true else
    CAP.frcN (directory p.plan i f) fun dir =>
    let n := width panel
    if Routing.bytes dir (2*tileId panel.d (pos panel 0)) (2*n*n)=0 then true else
    CAP.frcN (faceRecord p.plan i f) fun r => Pair.forceInt (fee p i f) fun bound =>
    CAP.Enum.allBelow (tile panel bank s' ls bound f r dir) (n*n)
theorem sound {p panel i} (bank : Plane.Bank panel) (h : page p panel bank i=true) : pageCheck p panel i=true := by
  apply Plane.sound bank
  simp only [page,Plane.page,frcE,Pair.forceInt_eq,FaceEnum.all_spec] at h ⊢
  intro f;specialize h f
  split at h
  · rename_i shallow;exact if_pos shallow
  · rename_i active
    rw [if_neg active]
    split at h
    · rename_i empty;exact if_pos empty
    · rename_i nonempty
      rw [if_neg nonempty]
      apply (CAP.Enum.allBelow_iff _ _).mpr
      intro j hj
      exact tile_sound _ _ _ _ _ _ _ _ _ ((CAP.Enum.allBelow_iff _ _).mp h j hj)
#print axioms sound
end
end T20.FaceWide.Fast
