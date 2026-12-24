import T20.FaceLeaf0CoarseAngles
import T20.DihedralWords
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def coarseCosWords (x : Fin 8) := ∀ y z : Fin 8, ∀ k : Fin 12,
    let a := Fin.ofNat 3 (k.val/4)
    let e := Fin.ofNat 4 (k.val%4)
    (∀ i, node (coarseCube x y z) i ⟨3+k.val,by omega⟩ = Dihedral.corner8 x y z a e i) ∧
    loss (coarseCube x y z) ⟨6+k.val,by omega⟩ = Dihedral.loss8 x y z a e

private theorem radial_chi (u v w : ℝ) : Dihedral.lin u v w * Dihedral.rad v * Dihedral.rad w = TwoFace.chi u v w := by
  have root (t : ℝ) : Real.sqrt (2-2*t) = Real.sqrt 2 * Real.sqrt (1-t) := by
    rw [show 2-2*t = 2*(1-t) by ring,Real.sqrt_mul (by positivity : (0:ℝ)≤2)]
  have den : Real.sqrt (2-2*v)*Real.sqrt (2-2*w) = 2*Real.sqrt (1-v)*Real.sqrt (1-w) := by
    rw [root v,root w]
    calc
      _ = (Real.sqrt 2)^2*Real.sqrt (1-v)*Real.sqrt (1-w) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : (0:ℝ)≤2)]
  unfold Dihedral.lin Dihedral.rad TwoFace.chi
  rw [← den,div_eq_mul_inv,mul_inv_rev]; ring

theorem cyclic_weighted (Y : Config) (f : Facet) (k : Fin 12) :
    let a := Fin.ofNat 3 (k.val/4)
    let e := Fin.ofNat 4 (k.val%4)
    (2:ℝ)^24*Dihedral.rotatedVal a (2*e.val+1) (productAt Y f 0) (productAt Y f 1) (productAt Y f 2) = χ Y f k := by
  let a := Fin.ofNat 3 (k.val/4)
  let e := Fin.ofNat 4 (k.val%4)
  have rot (a : Axis) : Dihedral.rotated (productAt Y f 0) (productAt Y f 1) (productAt Y f 2) a =
      (productAt Y f a,productAt Y f (a+1),productAt Y f (a+2)) := by fin_cases a <;> rfl
  dsimp only [χ,Dihedral.rotatedVal]
  rw [rot,cyclic_chi]
  simp only [Dihedral.val,Dihedral.zeta,Dihedral.step,zPower,productAt,div_eq_mul_inv]
  rw [show ∀ (p v w q : ℝ), q * Dihedral.lin p v w * Dihedral.rad v * Dihedral.rad w = q * TwoFace.chi p v w by
    intro p v w q; rw [← radial_chi]; ring]
  ring

theorem coarse_dihedral_of {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 8) (atC : located h f = coarseCube x y z)
    (rows : coarseCosWords x) (cut : Dihedral.check8 x y z) (k : Fin 12) :
    let d := components f (located h f)
    χ Y f k ≤ FaceCell.mean (massAt h f) (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ) := by
  let a := Fin.ofNat 3 (k.val/4)
  let e := Fin.ofNat 4 (k.val%4)
  have ac := (coarse_support h f x y z atC).1
  rw [atC,(coarseWord x y z).1] at ac
  have p := Dihedral.physical8_from x y z cut ac a e (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1
  have vx : AngleCells.val8 x (abc h f 0) = productAt Y f 0 := coarseVal h f x y z atC 0
  have vy : AngleCells.val8 y (abc h f 1) = productAt Y f 1 := coarseVal h f x y z atC 1
  have vz : AngleCells.val8 z (abc h f 2) = productAt Y f 2 := coarseVal h f x y z atC 2
  change 2^24*Dihedral.rotatedVal a (2*e.val+1) (AngleCells.val8 x (abc h f 0)) (AngleCells.val8 y (abc h f 1)) (AngleCells.val8 z (abc h f 2)) ≤ _ at p
  rw [vx,vy,vz,show (2:ℝ)^24*Dihedral.rotatedVal a (2*e.val+1) (productAt Y f 0) (productAt Y f 1) (productAt Y f 2) = χ Y f k from cyclic_weighted Y f k] at p
  dsimp only
  rw [atC]
  simpa only [components,(rows y z k).1,(rows y z k).2,massAt,abc,a,e] using p
#print axioms coarse_dihedral_of
end
end T20.FaceLeaf0
