import T20.Quick.Fine
import T20.Quick.Coeff
namespace T20.Quick.Fine2
open T20 T20.FaceTile T20.FaceSparse T20.FacePlan T20.Routing T20.FaceWide T20.FaceWide.Fast T20.Quick.Coeff T20.Quick.Fine
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option Elab.async false
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

/-- `Fine.tile` with the face coefficients supplied by `pay` and the unrolled mask expansion. -/
def tile (p : Panel) (sel : Nat → (Kernel.Table → Bool) → Bool) (pay : (Axis → Nat) → Kernel.Table → List FaceTile.Group → Bool)
    (s : Seed) (lines : Nat) (f : Fin 36) (r dir : Nat) (atY : Nat) : Bool :=
  let t := pos p atY
  CAP.frcN (tileOffset dir p.d t) fun off =>
    if off=0 then true else CAP.frcN (nGroups r off) fun count =>
    if count=0 then true else
    let tail := tag r off (count-1)
    if tail<2 then !(List.range count).any (fun j => decide (2≤tag r off j)) else
      Unrolled.packGroups (localRates r off) fun gs => Sliced.cache3 (fun a => bytes lines (16*Sliced.rowStart s f a (8 <<< p.d) t) 128) fun ls =>
        sel atY fun tb => pay ls tb gs

/-- The coefficients of a face; they do not depend on the panel. -/
def source (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) : Face := physicalFace s lines bound f 8 ⟨0,0,0⟩

private theorem independent (m l a b n) : Fast.calculate ⟨m,l,a,n⟩ = Fast.calculate ⟨m,l,b,n⟩ := by
  funext ls t gs
  simp only [Fast.calculate,Fast.small]

theorem fixed (s l b f n t) : Fast.calculate (source s l b f) = Fast.calculate (physicalFace s l b f n t) := by
  unfold source physicalFace
  exact independent _ _ _ _ _

theorem tile_eq (p sel s l b f r dir k) :
    tile p sel (Fast.calculate (source s l b f)) s l f r dir k = Fine.tile p sel s l b f r dir k := by
  simp only [tile,Fine.tile,Unrolled.packGroups_eq,FaceRoot.packGroups_eq,fixed s l b f (8 <<< p.d) (pos p k)]

def page (p : FaceSparse.Page) (panel : Panel) (sel : Nat → (Kernel.Table → Bool) → Bool) (i : Nat) : Bool :=
  let s := seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top => CAP.frcN (leafLines p i) fun ls =>
  let s' := {s with root:=u,topology:=top}
  FaceEnum.all fun f : Fin 36 =>
    if depth s'<panel.d then true else
    CAP.frcN (directory p.plan i f) fun dir =>
    let n := width panel
    if Routing.bytes dir (2*tileId panel.d (pos panel 0)) (2*n*n)=0 then true else
    CAP.frcN (faceRecord p.plan i f) fun r => Pair.forceInt (fee p i f) fun bound =>
    forced (source s' ls bound f) fun m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b =>
      guard m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b &&
        CAP.Enum.allBelow (tile panel sel (scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) s' ls f r dir) (n*n)

theorem page_ok {p : FaceSparse.Page} {panel : Panel} {sel : Nat → (Kernel.Table → Bool) → Bool} {i : Nat}
    (h : page p panel sel i = true) : Fine.page p panel sel i = true := by
  simp only [page,Fine.page,frcE,Pair.forceInt_eq,FaceEnum.all_spec,forced_eq] at h ⊢
  intro f;specialize h f
  split at h
  · rename_i shallow;exact if_pos shallow
  · rename_i active
    rw [if_neg active]
    split at h
    · rename_i empty;exact if_pos empty
    · rename_i nonempty
      rw [if_neg nonempty]
      obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp h
      rw [scalar_eq _ valid] at ok
      apply (CAP.Enum.allBelow_iff _ _).mpr
      intro j hj
      rw [← tile_eq]
      exact (CAP.Enum.allBelow_iff _ _).mp ok j hj

/-- Same statement as `Fast.verified`; the exact original check stays as fallback. -/
theorem verified {p panel i} (bank : Plane.Bank panel) (sel : Nat → (Kernel.Table → Bool) → Bool)
    (hs : Selects panel bank sel)
    (h : (page p panel sel i || Plane.page p panel bank i) = true) : pageCheck p panel i=true := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · exact Fast.sound bank (Fine.page_ok hs (page_ok a))
  · exact Plane.sound bank a
#print axioms verified
end
end T20.Quick.Fine2
