import T20.Independent12.MinimumTables
import T20.CensusSpan

noncomputable section
namespace T20.PackedCensus
open Hull20 CensusAssociation Finset

def MinSpan (src dst : Nat → Nat) (n count lo hi : Nat) (select : Census.HistSet) :=
  ∀ j, lo ≤ j → j < hi → select.contains (graphHist (src j)) = true →
    ∀ H, SplitOf (laneGraph 24 (src j)) n H →
    Census.histAllowed (n+1) (Census.histogram H) = true →
    ∃ k < count, Same (laneGraph 24 (dst k)) H

theorem MinSpan.join {src dst n count lo mid hi select}
    (l : MinSpan src dst n count lo mid select) (r : MinSpan src dst n count mid hi select) :
    MinSpan src dst n count lo hi select :=
  fun j jl jh => (lt_or_ge j mid).elim (fun a => l j jl a) (fun b => r j b jh)

theorem Span.minimum {src dst n count lo hi} (span : Span src dst n count lo hi)
    (select : Census.HistSet) : MinSpan src dst n count lo hi select :=
  fun j jl jh _ => span j jl jh

def MinReach (src : Nat → Nat) (n count : Nat) (select : Census.HistSet) :=
  ∀ G : AdjTable, Mesh G → Linked G (support G) → Separates G → (support G).card = n →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Census.histAllowed n (Census.histogram G) = true →
    select.contains (Census.histogram G) = true →
    ∃ j < count, Same (laneGraph 24 (src j)) G

theorem min_step {src dst : Nat → Nat} {n count next : Nat} {before after : Census.HistSet}
    (lo : 6 ≤ n) (hi : n < 20)
    (fit : ∀ i, src i < 2^(24*n))
    (table : after.every (Census.minimumTest (n+1) before.contains) = true)
    (reach : MinReach src n count before)
    (proof : MinSpan src dst n next 0 count before) :
    MinReach dst (n+1) next after := by
  intro G mesh conn sep sz weight allowed narrow
  obtain ⟨u,v,a,b,c,small,minimum⟩ := mesh.preferred conn sep (by omega) weight
  have hv : v ∈ support G := mem_support.mpr ⟨_,mesh.rev c.edge⟩
  have size : (support (merge G u v)).card = n := by
    rw [c.merge_support,card_erase_of_mem hv,sz]
    omega
  have prev := Census.merge_allowed c mesh lo hi sz allowed
  have keep := Census.preferred_allowed c mesh small minimum (by omega) sz
    (Census.HistSet.sound table narrow)
  obtain ⟨j,hj,iso⟩ := reach _ (c.merge_mesh mesh) (c.merge_conn conn)
    (c.merge_separates mesh sep) size (c.weight weight) prev keep
  have active : before.contains (graphHist (src j)) = true := by
    rw [graphHist_eq,histogram_invariant iso]
    exact keep
  exact proof j (Nat.zero_le j) hj active G
    (c.inverse_split hi size iso (supported_prefix hi (fit j) iso size)) allowed

#print axioms min_step
end T20.PackedCensus
