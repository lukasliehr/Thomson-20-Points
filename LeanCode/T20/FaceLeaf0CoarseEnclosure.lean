import T20.FaceLeaf0CoarseWords
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
theorem coarse_enclosed_of {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 8) (atC : located h f = coarseCube x y z)
    (cut : Dihedral.check8 x y z) : Enclosed Y h f :=
  ⟨(coarse_support h f x y z atC).1,(coarse_support h f x y z atC).2,
   fun a => (coarse_angles h f x y z atC a).1,fun a => (coarse_angles h f x y z atC a).2,
   coarse_dihedral_of h f x y z atC (coarseCos x) cut⟩
#print axioms coarse_enclosed_of
end
end T20.FaceLeaf0
