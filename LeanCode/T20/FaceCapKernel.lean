import T20.FaceRootDense
import T20.FaceRootCap
import T20.FaceRootControlKernel
namespace T20.FaceRoot
open FaceTile
noncomputable section
def valGroups (u : Nat) (f : Face) := packGroups (parts u) fun gs => FaceEnum.packedRun f Dense.original gs
def storedAffine (s : Seed) (f : Fin 36) (F : Face) :=
  FaceEnum.all (fun a => freeze (fun k : Fin 11 => originals s f a k.val)
    (fun z => Control.check z (fun q v => F.line a (Fin.ofNat 8 q) v)))
private theorem affine_spec (s : Seed) (f : Fin 36) (F : Face) : storedAffine s f F=affineOK s f F := by
  simp only [storedAffine,freeze_eq,Control.check_spec,FaceEnum.all_eq,affineOK]
def faceKernel (p : BatchPage) (i : Nat) (s : Seed) (f : Fin 36) :=
  CAP.frcN (faceNo i f) fun k =>
  CAP.frcN (start p.data k) fun a => CAP.frcN (start p.data (k+1)) fun b =>
  CAP.frcN (Routing.bytes p.data.masks a (b-a)) fun gs =>
  CAP.frcN (profile p.data i f) fun v => Pair.forceInt (fee p.data i f) fun bound =>
    let F := inputFace v bound
    (0<Routing.bytes gs 0 1 && Routing.bytes gs 0 1<31 && b==a+1+76*Routing.bytes gs 0 1 && valGroups gs F) &&
    (angleCap s f F && storedAffine s f F) && fastCoverage (parts gs) (FaceRate.record p.shape k)
def checkLeaf (p : BatchPage) (i : Nat) :=
  let s := atSeed p.graph p.data i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top =>
    FaceEnum.all (faceKernel p i {s with root:=u,topology:=top})

private theorem frcE {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl
theorem perFace (p : BatchPage) (i : Nat) (f : Fin 36) :
    faceKernel p i (atSeed p.graph p.data i) f=capCheck p i f := by
  simp only [faceKernel,capCheck,frcE,Pair.forceInt_eq,valGroups,passCap,Dense.data_eq,storedAffine,affineCap,freeze_eq,Control.check_spec]
theorem live (p : BatchPage) (i : Nat) : checkLeaf p i=true ↔ ∀ f,verify p i f=true := by
  simp only [checkLeaf,frcE,FaceEnum.all_spec]
  change (∀ f,faceKernel p i (atSeed p.graph p.data i) f=true) ↔ _
  simp only [perFace,capCheck_eq]
#print axioms live
end
end T20.FaceRoot
