import T20.GeometryDummyBudget
import T20.GeometryDummyData
import T20.GeometryDummyScalar805
import T20.SepCap
import T20.GeometryHullInterior
import T20.HullBoundaryTiles
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Dummy
theorem cap805Valid (h₂ : cap805.Checked 2 1 1) (h₃ : cap805.Checked 1 1 1) : cap805.Valid :=
  ⟨by norm_num [Certificate.h,cap805],⟨rfl,rfl⟩,Scalar805.inverse,Scalar805.radial,h₂,h₃⟩
theorem support805_of_valid (hv : cap805.Valid) {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hu : T20.energy Y≤150.881568334) (n : V) (hn : ‖n‖=1) : ∃i,(805/1000:ℝ)<⟪n,Y i⟫ := by
  by_contra! fail
  have e := cap805.bound_energy ha hs hn (fun i j hij => (Separation.cap0778 ha hs hu i j hij).le)
    (by simpa [Certificate.h,cap805] using fail) hv
  have hl : (150.882072619:ℝ) < 190*(cap805.poleConstant:ℝ)+1140*(cap805.freeConstant:ℝ) := by norm_num [cap805]
  linarith only [hl,e,hu]
end T20.Dummy
