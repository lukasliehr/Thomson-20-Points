import T20.FaceFast.Replay
namespace T20.Quick.Fine
open T20 T20.FaceTile T20.FaceSparse T20.FacePlan T20.Routing T20.FaceWide T20.FaceWide.Fast
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option Elab.async false
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

/-- A direct selector for the tables of one panel. -/
def Selects (p : Panel) (bank : Plane.Bank p) (sel : Nat → (Kernel.Table → Bool) → Bool) : Prop :=
  ∀ (k : Kernel.Table → Bool) (i : Nat), i < width p*width p → sel i k = k (bank.data i)

def tile (p : Panel) (sel : Nat → (Kernel.Table → Bool) → Bool) (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (r dir : Nat) (atY : Nat) : Bool :=
  let t := pos p atY
  CAP.frcN (tileOffset dir p.d t) fun off =>
    if off=0 then true else CAP.frcN (nGroups r off) fun count =>
    if count=0 then true else
    let tail := tag r off (count-1)
    if tail<2 then !(List.range count).any (fun j => decide (2≤tag r off j)) else
      FaceRoot.packGroups (localRates r off) fun gs => Sliced.cache3 (fun a => bytes lines (16*Sliced.rowStart s f a (8 <<< p.d) t) 128) fun ls =>
        sel atY fun tb => calculate (physicalFace s lines bound f (8 <<< p.d) t) ls tb gs

theorem tile_eq {p : Panel} {bank : Plane.Bank p} {sel} (hs : Selects p bank sel) (s l b f r dir) {k : Nat}
    (hk : k < width p*width p) : tile p sel s l b f r dir k = Fast.tile p bank s l b f r dir k := by
  simp only [tile,Fast.tile,fun c => hs c k hk]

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
    CAP.Enum.allBelow (tile panel sel s' ls bound f r dir) (n*n)

theorem page_ok {p : FaceSparse.Page} {panel : Panel} {bank : Plane.Bank panel} {sel} (hs : Selects panel bank sel)
    {i} (h : page p panel sel i = true) : Fast.page p panel bank i = true := by
  simp only [page,Fast.page,frcE,Pair.forceInt_eq,FaceEnum.all_spec] at h ⊢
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
      rw [← tile_eq hs _ _ _ _ _ _ hj]
      exact (CAP.Enum.allBelow_iff _ _).mp h j hj

/-- Same statement as `Fast.verified`; the exact original check stays as fallback. -/
theorem verified {p panel i} (bank : Plane.Bank panel) (sel : Nat → (Kernel.Table → Bool) → Bool)
    (hs : Selects panel bank sel)
    (h : (page p panel sel i || Plane.page p panel bank i) = true) : pageCheck p panel i=true := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · exact Fast.sound bank (page_ok hs a)
  · exact Plane.sound bank a
#print axioms verified
end
end T20.Quick.Fine
