import T20.GapOrdinary.AllEndpoints
import T20.Gap.Slabs
import T20.Gap.Certified0
import T20.Gap.Certified1
import T20.Gap.Certified2
import T20.Gap.Certified4
import T20.Gap.Certified5
import T20.Gap.Certified6

namespace T20
open Gap Gap.Marked
noncomputable section

/-- Eight endpoint inequalities and both three-band interpolations. -/
theorem verified_ranges : Gap.RangeChecks :=
  Gap.Marked.ranges GapOrdinary.ordinary_all
    ⟨Case0.original_sign,
     Case1.original_sign,
     Case2.original_sign,
     Case4.original_sign,
     Case5.original_sign,
     Case6.original_sign⟩

#print axioms verified_ranges
end
end T20
