import T20.CensusPosition
import T20.CensusBank20
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation
namespace Permitted
theorem stack {n : Nat} {G : AdjTable} (h : Permitted n G) : Stack n G := by
  induction h with
  | base iso _ => exact .oct iso
  | step c sz _ _ prev => exact .contract c sz prev

theorem allowed {n : Nat} {G : AdjTable} (h : Permitted n G) : Census.histAllowed n (Census.histogram G) = true := by
  cases h with
  | base _ fit => exact fit
  | step _ _ fit _ => exact fit
end Permitted
theorem exhausted_of_archive
    (allRows : ∀ {G : AdjTable}, Stack 20 G → Mesh G → (support G).card=20 →
      Census.histAllowed 20 (Census.histogram G)=true → ∃ i < 33493, Same (laneGraph 24 (bank20 i)) G) :
    T20.CensusExhausted :=
  fun _ mesh size h => allRows h.stack mesh size h.allowed
end T20.PackedCensus
