import T20.HullGlobalAssembly
import T20.Independent12.FastEight
import T20.ShortArc.Distance
import T20.RangeProgress
import T20.Rank.Progress
import T20.Chamber.Settled
import T20.RefPrice.Progress
import T20.Chamber.MoveProgress
import T20.FaceVerifiedPages
import T20.LedgerProgress
import T20.CapPending
import T20.Independent12.FastCap
import T20.Independent12.MinimumCover
import T20.Independent12.PreferredCensus

namespace T20
open CaseGeometry TerminalDomain
noncomputable section

/-- Choose the supporting facets and derive the last near-distance inequality
from the marked bands, without an assumed triangulation or distance theorem. -/
theorem build_atlas (ranges : Gap.RangeChecks) (contacts : Counts.Remaining)
    (Y : Config) (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < inner ℝ n (Y i)) :
    Nonempty (GeometricAtlas Y) := by
  let F := chooseFacets ha (by norm_num : (0:ℝ)≤0.805) cap
  exact ⟨⟨F,ShortArc.distance_three F ha hs hu contacts.marked cap ranges⟩⟩

structure TerminalChecks : Prop where
  reference : ReferenceStage.Price.Gaps
  chamberCuts : Chamber.Move.Local.OpenCuts
  rankCells : Rank.Traverse.Outstanding

theorem TerminalChecks.toRemainder (h : TerminalChecks) : TerminalRemainder := by
  have trees := Rank.original_tree_exclusions (Rank.Traverse.reduce h.rankCells)
  exact ⟨fun _ hy _ hull _ => ReferenceStage.Price.all_prices h.reference.close hy hull,
    fun _ => Chamber.excluded 0 (h.chamberCuts.finish 0) (Chamber.Price.final_prices 0),
    fun _ => Chamber.excluded 1 (h.chamberCuts.finish 1) (Chamber.Price.final_prices 1),
    trees.1,trees.2,
    fun _ ha _ hull _ => Octa.factors_of_balance ha hull (Octa.balance_of_finite Octa.finite_checks ha)⟩

/-- Outstanding checks at the interface with the numerical workers. -/
structure RemainingChecks : Prop where
  face : FaceRoute.Replay.OpenPages
  terminal : TerminalChecks

theorem showcase_of_remaining_checks (h : RemainingChecks) : Conclusion := by
  apply showcase_of_outstanding
  refine ⟨?_,?_,h.terminal.toRemainder⟩
  · intro Y ha hs hu
    have checked := FiniteLedger.complete
    have shell := Dummy.shell_of_sign Bern.PoleStrongT3.Fresh.certified
    obtain ⟨A⟩ := build_atlas verified_ranges checked.contacts Y ha hs hu (shell.support ha hs hu)
    exact A.minimum_cover shell checked.contacts checked.degree
      Spoke.EightAssembly.fastComparison preferred_census ha hs hu
  · intro r route Y ha hs geometry hu
    by_cases first : r.mask=FaceLeaf0.mask
    · rw [first] at geometry
      have excl := FaceLeaf0.excluded Y ha geometry
      exact (not_lt_of_ge hu) (by norm_num at excl ⊢; exact excl)
    exact FaceRoute.Replay.excludes h.face r route first Y ha hs geometry hu

#print axioms build_atlas
#print axioms showcase_of_remaining_checks
end
end T20
