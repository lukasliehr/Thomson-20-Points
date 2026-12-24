import T20.CensusThinProof
import T20.CensusThinReceipt
namespace T20.PackedCensus.Thin
theorem Covered.sound {src dst : Nat → Nat} {n count lo hi : Nat} (hn : n<20)
    (h : Covered src dst n count lo hi) : Span src dst n count lo hi := by
  induction h with
  | checked ok => exact certified hn ok
  | join _ _ left right => exact Span.join left right
#print axioms Covered.sound
end T20.PackedCensus.Thin
