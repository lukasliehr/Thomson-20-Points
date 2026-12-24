import T20.Rank.TileMesh
namespace T20.Rank.Tile
open CaseGeometry Faces
noncomputable section

def physical (r : R) := mesh (graph r)
def coord (r : R) (Y : Config) (f : Fin 36) := FaceGraph.productAt (physical r) Y f

theorem coord_eq (r : R) (Y : Config) (f : Fin 36) (a : A) :
    coord r Y f a = prod r Y (pick r f a) := by
  simp only [coord,physical,prod,pick,FaceGraph.productAt,FaceGraph.edgeProduct,FaceGraph.edgeAt,
    ((labels_ok (graph r)).2 f a).2,((labels_ok (graph r)).1 _).1,((labels_ok (graph r)).1 _).2]

theorem angle_eq (r : R) (Y : Config) (f : Fin 36) (a : A) :
    2^24*AngleCells.thetaAt (coord r Y f 0) (coord r Y f 1) (coord r Y f 2) a = theta r Y f a := by
  rw [coord,physical,FaceGraph.angle_at (mesh_ok (graph r))]
  simp only [FaceGraph.polar, FaceGraph.edgeProduct, theta,angleAt,key,
    ((labels_ok (graph r)).2 f a).1,((labels_ok (graph r)).2 f a).2,
    ((labels_ok (graph r)).1 _).1,((labels_ok (graph r)).1 _).2]

theorem chord_eq (r : R) (Y : Config) (f : Fin 36) (a : A) :
    chiAt (graph r) Y (corner36 f a) = TwoFace.chi (coord r Y f a)
      (coord r Y f (a+1)) (coord r Y f (a+2)) := by
  rw [coord,physical,←FaceGraph.cyclic_chi (mesh_ok (graph r))]
  simp only [FaceGraph.chordCos,FaceGraph.edgeProduct,chiAt,key,
    ((labels_ok (graph r)).2 f a).1,((labels_ok (graph r)).2 f a).2,
    ((labels_ok (graph r)).1 _).1,((labels_ok (graph r)).1 _).2]

private theorem radial_chi (u v w : ℝ) : Dihedral.lin u v w * Dihedral.rad v * Dihedral.rad w = TwoFace.chi u v w := by
  have root (t : ℝ) : Real.sqrt (2-2*t)=Real.sqrt 2*Real.sqrt (1-t) := by rw [show 2-2*t=2*(1-t) by ring,Real.sqrt_mul (by positivity : (0:ℝ)≤2)]
  have den : Real.sqrt (2-2*v)*Real.sqrt (2-2*w)=2*Real.sqrt (1-v)*Real.sqrt (1-w) := by
    rw [root v,root w]
    calc
      _=(Real.sqrt 2)^2*Real.sqrt (1-v)*Real.sqrt (1-w) := by ring
      _=_ := by rw [Real.sq_sqrt (by positivity : (0:ℝ)≤2)]
  unfold Dihedral.lin Dihedral.rad TwoFace.chi; rw [←den,div_eq_mul_inv,mul_inv_rev];ring



theorem rotated (r : R) (Y : Config) (f : Fin 36) (k : K) :
    (2:ℝ)^24*Dihedral.rotatedVal (axis k) (2*(exponent k).val+1)
      (coord r Y f 0) (coord r Y f 1) (coord r Y f 2) = chi r Y f k := by
  let p := coord r Y f
  have rot (a : A) : Dihedral.rotated (p 0) (p 1) (p 2) a=(p a,p (a+1),p (a+2)) := by
    fin_cases a <;> rfl
  dsimp only [chi,Dihedral.rotatedVal]
  change (2:ℝ)^24*Dihedral.val _ (Dihedral.rotated (p 0) (p 1) (p 2) _).1 _ _=_
  rw [rot,chord_eq]
  simp only [Dihedral.val,Dihedral.zeta,Dihedral.step,p,power,←coord_eq,div_eq_mul_inv]
  rw [show ∀ (u v w q : ℝ),q*Dihedral.lin u v w*Dihedral.rad v*Dihedral.rad w=q*TwoFace.chi u v w by
    intro u v w q;rw [←radial_chi];ring]
  ring

#print axioms rotated
#print axioms angle_eq
end
end T20.Rank.Tile
