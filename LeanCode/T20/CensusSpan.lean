import T20.CensusStream
namespace T20.PackedCensus
open T20.Hull20
def Span (src dst : Nat → Nat) (n count lo hi : Nat) :=
  ∀ j, lo ≤ j → j < hi → ∀ H, SplitOf (T20.CensusAssociation.laneGraph 24 (src j)) n H →
    Census.histAllowed (n+1) (Census.histogram H) = true →
    ∃ k < count, Same (T20.CensusAssociation.laneGraph 24 (dst k)) H

theorem Span.join {src dst n count lo mi hi}
    (a : Span src dst n count lo mi) (b : Span src dst n count mi hi) :
    Span src dst n count lo hi :=
  fun j jl jh => (lt_or_ge j mi).elim (fun l => a j jl l) (fun l => b j l jh)

theorem Span.block {src dst count n base size bounds bytes} (hn : n < 20)
    (ok : streamBlock src dst count n base size bounds bytes = true) :
    Span src dst n count base (base+size) :=
  fun _ lo hi _ spl h => streamBlock_sound hn ok lo hi spl h
end T20.PackedCensus
