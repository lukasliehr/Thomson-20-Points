import T20.FaceSparseSlice
import T20.FaceWideKernel
namespace T20.FaceWide.Plane
open FaceTile FacePlan FaceSparse
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
structure Bank (p : Panel) where
  data : Nat → Kernel.Table
  matching : ∀ k,k<width p*width p → Kernel.Matches (p.payload k) (data k)
  layer : Layer
  cols : ∀ k,k<width p*width p → Columns (p.payload k) (original layer (pos p k))
def tile (p : Panel) (bank : Bank p) (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (r dir : Nat) (atY : Nat) :=
  let t := pos p atY
  CAP.frcN (tileOffset dir p.d t) fun off =>
    if off=0 then true else CAP.frcN (nGroups r off) fun count =>
    if count=0 then true else
    let tail := tag r off (count-1)
    if tail<2 then !(List.range count).any (fun j => decide (2≤tag r off j)) else
      FaceRoot.packGroups (localRates r off) fun gs => Sliced.withFace s lines bound f (8 <<< p.d) t fun F =>
        Kernel.check F (bank.data atY) gs
theorem tile_sound (p : Panel) (bank : Bank p) (s l b f r dir k) (hk : k<width p*width p)
    (h : tile p bank s l b f r dir k=true) : capRun p s l b f r dir k=true := by
  simp only [tile,capRun,frcE,Sliced.withFace_eq,FaceRoot.packGroups_eq] at h ⊢
  generalize eqo : tileOffset dir p.d (pos p k)=off at h ⊢
  by_cases z : off=0
  · simpa only [if_pos z] using h
  by_cases missing : nGroups r off=0
  · simpa only [if_neg z,if_pos missing] using h
  by_cases empty : tag r off (nGroups r off-1)<2
  · simpa only [if_neg z,if_neg missing,if_pos empty] using h
  simp only [if_neg z,if_neg missing,if_neg empty] at h ⊢
  exact Kernel.accepted (bank.matching _ hk) (decoded _ _ _ _ (bank.cols _ hk) stripes_checked) (data_bounds _ _) h
def page (p : FaceSparse.Page) (panel : Panel) (bank : Bank panel) (i : Nat) :=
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
theorem sound {p panel i} (bank : Bank panel) (h : page p panel bank i=true) : pageCheck p panel i=true := by
  apply Sliced.sound
  simp only [page,Sliced.page,frcE,Pair.forceInt_eq,FaceEnum.all_spec] at h ⊢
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
      rw [Sliced.tile_eq]
      exact tile_sound _ _ _ _ _ _ _ _ _ hj ((CAP.Enum.allBelow_iff _ _).mp h j hj)
end
end T20.FaceWide.Plane
