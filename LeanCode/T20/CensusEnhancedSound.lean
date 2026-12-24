import T20.CensusOptimizedSpan
import T20.CensusCachedWords
namespace T20.PackedCensus.Cached
theorem Covered.sound {src dst n count a b} (hn : n<20) (h : Covered src dst n count a b) : Span src dst n count a b := by
  induction h with
  | checked test => exact toSpan ProfileCache.safe hn test
  | join _ _ first last => exact Span.join first last
#print axioms Covered.sound
end T20.PackedCensus.Cached
