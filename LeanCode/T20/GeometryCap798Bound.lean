import T20.GeometryDummyBudget
import T20.GeometryDummyData
import T20.GeometryDummyScalar798
import T20.SepCap
import T20.GeometryHullInterior
import T20.HullBoundaryTiles
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Dummy
theorem cap798Valid (h₂ : cap798.Checked 2 1 1) (h₃ : cap798.Checked 1 1 1) : cap798.Valid :=
  ⟨by norm_num [Certificate.h,cap798],⟨rfl,rfl⟩,Scalar798.inverse,Scalar798.radial,h₂,h₃⟩
theorem support798_of_valid (hv : cap798.Valid) {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hu : T20.energy Y≤150.881568334) (n : V) (hn : ‖n‖=1) : ∃i,(798/1000:ℝ)<⟪n,Y i⟫ := by
  by_contra! fail
  have e := cap798.bound_energy ha hs hn (fun i j hij => (Separation.cap0778 ha hs hu i j hij).le)
    (by simpa [Certificate.h,cap798] using fail) hv
  have hl : (150.882263156:ℝ) < 190*(cap798.poleConstant:ℝ)+1140*(cap798.freeConstant:ℝ) := by norm_num [cap798]
  linarith only [hl,e,hu]
end T20.Dummy
