import T20.CensusWordHistogram
import T20.GlobalAtlas
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation Finset
open scoped Classical
noncomputable section

def Layer (n count next : Nat) (bank dst : Nat → Nat) :=
  ∀ j < count, ∀ H, SplitOf (laneGraph 24 (bank j)) n H →
    Census.histAllowed (n+1) (Census.histogram H) = true → ∃ k < next, Same (laneGraph 24 (dst k)) H

theorem supported_prefix {g n : Nat} {G : AdjTable} (hn : n < 20) (hg : g < 2^(24*n))
    (iso : Same (laneGraph 24 g) G) (size : (support G).card=n) : Prefix n (laneGraph 24 g) := by
  obtain ⟨p,hp⟩ := iso
  have sz : (support (laneGraph 24 g)).card = n := by
    rw [←size]
    apply card_bij (fun i _ => p i) (fun i hi => (matches_support hp i).mp hi)
      (fun _ _ _ _ eq => p.injective eq)
    intro j hj
    exact ⟨p.symm j,(matches_support hp _).mpr (by simpa using hj),p.apply_symm_apply _⟩
  have v : (vertex n).val=n := Nat.mod_eq_of_lt hn
  have sub : support (laneGraph 24 g) ⊆ Iio (vertex n) := by
    intro i hi
    obtain ⟨j,hj⟩ := mem_support.mp hi
    rw [mem_Iio,Fin.lt_def,v]
    by_contra! le
    have z : g < 2^(24*i.val+j.val) := hg.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow z).symm.trans hj)
  have e := eq_of_subset_of_card_le sub (by rw [Fin.card_Iio,v,sz])
  intro i hi
  exact mem_support.mp (e ▸ (mem_Iio.mpr (show i.val < (vertex n).val by omega)))

theorem stack_min {n G} (h : Stack n G) : 6 ≤ n := by
  induction h with
  | oct => omega
  | contract _ _ _ ih => omega

theorem reach_banks (bank : Nat → Nat → Nat) (count : Nat → Nat)
    (base : ∃ i < count 6, laneGraph 24 (bank 6 i) = octahedral)
    (fits : ∀ n i, i < count n → bank n i < 2^(24*n))
    (max : Nat) (limit : max ≤ 20)
    (levels : ∀ i, 6 ≤ i → i < max → Layer i (count i) (count (i+1)) (bank i) (bank (i+1)))
    {n G} (stack : Stack n G) (m : Mesh G) (sz : (support G).card=n) (hn : n ≤ max)
    (keep : Census.histAllowed n (Census.histogram G) = true) : ∃ i < count n, Same (laneGraph 24 (bank n i)) G := by
  induction stack with
  | oct iso =>
    obtain ⟨i,hi,e⟩ := base
    exact ⟨i,hi,e ▸ iso⟩
  | @contract k H u v a b h size prev ih =>
    have lo := stack_min prev
    have pac := Census.merge_allowed h m lo (by omega) sz keep
    obtain ⟨j,hj,iso⟩ := ih (h.merge_mesh m) size (by omega) pac
    exact levels k lo (by omega) j hj H (h.inverse_split (by omega) size iso
      (supported_prefix (by omega) (fits k j hj) iso size)) keep

end
end T20.PackedCensus
