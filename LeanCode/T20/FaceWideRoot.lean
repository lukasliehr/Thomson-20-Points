import T20.FaceWideDataN8X0Y0Z0
import T20.FaceCapKernel
import T20.FaceTileBoundN8X0Y0Z0
namespace T20.FaceWide.Root
open FaceTile FaceRoot
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
def groups (u : Nat) (f : Face) := packGroups (parts u) (Kernel.check f fastN8X0Y0Z0)
private theorem groups_sound (u f) (h : groups u f=true) : valGroups u f=true := by
  rw [groups,packGroups_eq] at h
  rw [valGroups,packGroups_eq,Dense.data_eq]
  exact Kernel.accepted sourceN8X0Y0Z0 (decoded _ _ _ _ boundN8X0Y0Z0 stripes_checked) (data_bounds _ _) h
def face (p : BatchPage) (i : Nat) (s : Seed) (f : Fin 36) :=
  CAP.frcN (faceNo i f) fun k =>
  CAP.frcN (start p.data k) fun a => CAP.frcN (start p.data (k+1)) fun b =>
  CAP.frcN (Routing.bytes p.data.masks a (b-a)) fun gs =>
  CAP.frcN (profile p.data i f) fun v => Pair.forceInt (fee p.data i f) fun bound =>
    let F := inputFace v bound
    (0<Routing.bytes gs 0 1 && Routing.bytes gs 0 1<31 && b==a+1+76*Routing.bytes gs 0 1 && groups gs F) &&
    (angleCap s f F && storedAffine s f F) && fastCoverage (parts gs) (FaceRate.record p.shape k)
theorem face_sound (p i s f) (h : face p i s f=true) : faceKernel p i s f=true := by
  simp only [face,faceKernel,frcE,Pair.forceInt_eq,Bool.and_eq_true_iff] at h ⊢
  exact ⟨⟨⟨h.1.1.1,groups_sound _ _ h.1.1.2⟩,h.1.2⟩,h.2⟩
def leaf (p : BatchPage) (i : Nat) :=
  let s := atSeed p.graph p.data i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top =>
    FaceEnum.all (face p i {s with root:=u,topology:=top})
theorem accepted (p i) (h : leaf p i=true) : ∀ f,verify p i f=true := by
  apply (FaceRoot.live _ _).mp
  simp only [leaf,checkLeaf,frcE,FaceEnum.all_spec] at h ⊢
  exact fun f => face_sound _ _ _ _ (h f)
#print axioms accepted
end
end T20.FaceWide.Root
