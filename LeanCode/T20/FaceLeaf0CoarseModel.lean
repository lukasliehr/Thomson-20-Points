import T20.FaceLeaf0PhysicalExclusion
import T20.Support8Sound
import T20.AngleInterior8All
namespace T20.FaceLeaf0
open FaceBinning CaseGeometry
noncomputable section
def coarseCube (x y z : Fin 8) : Cube := ⟨false,x,y,z⟩
def axis8 (x y z : Fin 8) (a : Axis) := if a=0 then x else if a=1 then y else z
private theorem coord8 (x y z : Fin 8) (a : Axis) : coordinate (coarseCube x y z) a = (axis8 x y z a).val := by fin_cases a <;> rfl
set_option maxHeartbeats 0
set_option maxRecDepth 60000
theorem coarseWord : ∀ (x y z : Fin 8), let b := coarseCube x y z
    rawSupport (cSlab b) (ci b) = Support8.err x y z ∧
    (∀ i, rawSupport (nSlab b i) (ni b i) = Support8.nodeAt x y z i) ∧
    (∀ (i : Corner) (a : Axis), node b i ⟨a.val,by omega⟩ = AngleCells.nodeCorner x y z a i) ∧
    (∀ a : Axis, loss b ⟨a.val,by omega⟩ = AngleCells.loss8 x y z false a ∧
      loss b ⟨3+a.val,by omega⟩ = AngleCells.loss8 x y z true a) := by decide +kernel

private theorem ends8 : ∀ x : Fin 8, Support8.low x = qk 2 x.val ∧ Support8.high x = qk 2 (x.val+1) := by decide +kernel

theorem coarseVal {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 8)
    (atC : located h f = coarseCube x y z) (a : Axis) :
    AngleCells.val8 (axis8 x y z a) (abc h f a) = productAt Y f a := by
  have e := (located_lerp h f a).2
  change GridSupport.lerp (abc h f a) (GridAngle.knot (sub (levelOf (located h f))) (coordinate (located h f) a))
    (GridAngle.knot (sub (levelOf (located h f))) (coordinate (located h f) a+1)) = _ at e
  rw [atC,coord8,show sub (levelOf (coarseCube x y z))=2 from rfl,← grid_real,← grid_real] at e
  simpa only [AngleCells.val8,(ends8 _).1,(ends8 _).2] using e

theorem coarse_support {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 8) (atC : located h f = coarseCube x y z) :
    0 ≤ rawSupport (cSlab (located h f)) (ci (located h f)) ∧ 0 ≤ ∑ i,massAt h f i*(margin (located h f) i:ℝ) := by
  have weak (a b : Axis) (hne : a≠b) := one_weak h f a b hne
  simp only [atC,coord8,show sub (levelOf (coarseCube x y z)) = 2 from rfl] at weak
  have strong : ¬ Support8.weak x y z := by
    rintro (q|q|q)
    · exact weak 0 1 (by decide) q
    · exact weak 0 2 (by decide) q
    · exact weak 1 2 (by decide) q
  have vv (a : Axis) := coarseVal h f x y z atC a
  have phys := supported h f
  have feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (AngleCells.val8 x (abc h f 0)) (AngleCells.val8 y (abc h f 1))
      (AngleCells.val8 z (abc h f 2)) := by
    rw [show AngleCells.val8 x (abc h f 0) = productAt Y f 0 from vv 0,
        show AngleCells.val8 y (abc h f 1) = productAt Y f 1 from vv 1,
        show AngleCells.val8 z (abc h f 2) = productAt Y f 2 from vv 2]
    norm_num [GridSupport.support,Support8.q,CaseGeometry.supportPoly] at phys ⊢
    exact phys
  have s := Support8.support_cell x y z _ _ _ (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1 strong feas
  rw [atC]
  refine ⟨(coarseWord x y z).1 ▸ s.1,?_⟩
  simp only [margin,(coarseWord x y z).2.1,(coarseWord x y z).1,Int.cast_add,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,massAt_total,one_mul]
  exact s.2
end
end T20.FaceLeaf0
