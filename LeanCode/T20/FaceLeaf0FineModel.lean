import T20.FaceLeaf0FineSource
namespace T20.FaceLeaf0
open CaseGeometry FaceBinning
noncomputable section
theorem regular16 : ∀ i : Fin 16, AngleCells.regular (FineCells.box 4 i.val) := by 
  unfold AngleCells.regular
  decide +kernel
private theorem subTo (x : Fin 16) (s : ℝ) : FineCells.coord (FineCells.box 4 x.val) s = Dihedral.at16 x s := rfl
theorem fine_support_of {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z)
    (agr : ∀ i, rowAgreement i) (nodes : ∀ i j k : Fin 17, FineCells.supportNode 4 i j k (GridAngle.row16 i j.val))
    (cut : FineCells.supportCell 4 x y z (FacePilot16.Data.err x)) :
    0 ≤ rawSupport (cSlab (located h f)) (ci (located h f)) ∧ 0 ≤ ∑ i,massAt h f i*(margin (located h f) i:ℝ) := by
  have weak (a b : Axis) (hne : a≠b) := one_weak h f a b hne
  simp only [atC,coord16,show sub (levelOf (fineCube x y z)) = 4 from rfl] at weak
  have strong : ¬ FineCells.weak 4 x y z := by
    rintro (q|q|q)
    · exact weak 0 1 (by decide) q
    · exact weak 1 2 (by decide) q
    · exact weak 2 0 (by decide) q
  have vv (a : Axis) := fineVal h f x y z atC a
  have phys := supported h f
  have feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (Dihedral.at16 x (abc h f 0)) (Dihedral.at16 y (abc h f 1))
      (Dihedral.at16 z (abc h f 2)) := by
    rw [show Dihedral.at16 x (abc h f 0) = productAt Y f 0 from vv 0,
        show Dihedral.at16 y (abc h f 1) = productAt Y f 1 from vv 1,
        show Dihedral.at16 z (abc h f 2) = productAt Y f 2 from vv 2]
    norm_num [GridSupport.support,Support8.q,CaseGeometry.supportPoly] at phys ⊢
    exact phys
  have s := FineCells.support_cell (m:=4) GridAngle.row16 nodes cut strong (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1 feas
  have e := (fineFields x y z 0 0 0).1
  change _ = FineCells.field 4 y.val z.val 0 (FacePilot16.Data.err x) at e
  rw [atC]
  refine ⟨e ▸ s.1,?_⟩
  simp only [margin,actual_sup agr,e,Int.cast_add,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,massAt_total,one_mul]
  exact s.2

theorem fine_angles_of {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z)
    (agr : ∀ i, rowAgreement i) (inv : Nat) (cut : FineCells.angular 4 x y z (FacePilot16.Data.err x) inv)
    (ac : 0 ≤ rawSupport (cSlab (located h f)) (ci (located h f))) (a : Axis) :
    let d := components f (located h f)
    FaceCell.mean (massAt h f) (fun i => (d.theta i a:ℝ))-(d.pos a:ℝ) ≤ θ Y f a ∧
    θ Y f a ≤ FaceCell.mean (massAt h f) (fun i => (d.theta i a:ℝ))+(d.neg a:ℝ) := by
  rw [atC,(fineFields x y z 0 0 0).1] at ac
  have p := FineCells.angle_cell (m:=4) GridAngle.row16 regular16 GridAngle.complete16 cut ac
    (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1 a
  have vx : Dihedral.at16 x (abc h f 0) = productAt Y f 0 := fineVal h f x y z atC 0
  have vy : Dihedral.at16 y (abc h f 1) = productAt Y f 1 := fineVal h f x y z atC 1
  have vz : Dihedral.at16 z (abc h f 2) = productAt Y f 2 := fineVal h f x y z atC 2
  dsimp only at p ⊢
  change _ ≤ (2:ℝ)^24*AngleCells.thetaAt (Dihedral.at16 x (abc h f 0)) (Dihedral.at16 y (abc h f 1)) (Dihedral.at16 z (abc h f 2)) a ∧
    (2:ℝ)^24*AngleCells.thetaAt (Dihedral.at16 x (abc h f 0)) (Dihedral.at16 y (abc h f 1)) (Dihedral.at16 z (abc h f 2)) a ≤ _ at p
  rw [vx,vy,vz,theta_at] at p
  rw [atC]
  have v := (fineFields x y z 0 a 0).2.2.2.2
  simpa only [components,θ,actual_ang agr,v.1,v.2.1,massAt,abc,FineCells.cubeLoss,FineCells.field,FineCells.signed,Dihedral.err16,Bool.false_eq_true,if_false,if_true,Nat.reduceMul] using p
end
end T20.FaceLeaf0
