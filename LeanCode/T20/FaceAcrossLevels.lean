import T20.FaceBankSliced
namespace T20.FaceBanks.Sliced
open FaceTile
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
def shared (p : FaceSparse.Page) (i : Nat) :=
  let s := FaceSparse.seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun mesh => CAP.frcN (FaceSparse.leafLines p i) fun lines =>
    let actual := {s with root:=u,topology:=mesh}
    FaceEnum.all (fun f : Fin 36 => FaceEnum.all (fun a : Axis =>
      freeze (fun k : Fin 11 => originals actual f a k.val) fun z =>
        FaceEnum.all (fun d : Fin 4 =>
          if FacePlan.depthFor s.grid<d.val then true else
            withRows actual lines f a (8 <<< d.val) (test d z))))
theorem shared_sound (p i) (h : shared p i=true) : FaceEnum.all (perLeaf p i)=true := by
  apply (FaceEnum.all_spec _).mpr;intro d
  simp only [shared,frcE,freeze_eq,FaceEnum.all_spec,rows_eq,test_eq] at h
  simp only [perLeaf,frcE]
  split
  · rfl
  · rename_i active
    apply (FaceEnum.all_spec _).mpr;intro f
    unfold perFace
    apply (FaceEnum.all_spec _).mpr;intro a
    rw [freeze_eq];simpa only [if_neg active] using h f a d
#print axioms shared_sound
end
end T20.FaceBanks.Sliced
