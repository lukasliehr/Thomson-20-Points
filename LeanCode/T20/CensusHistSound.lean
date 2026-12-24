import T20.GlobalContract
import T20.CensusHistData
import CAP.Core.PackedLemmas

namespace T20.Hull20.Census
open Finset
open scoped Classical
noncomputable section

def degreeSum (S : Finset Vertex) (d : Vertex → Nat) : Nat := ∑ i ∈ S, degUnit (d i)

theorem degreeSum_slots (S : Finset Vertex) (d : Vertex → Nat) (hd : ∀ i ∈ S, d i < 20) :
    degreeSum S d = CAP.packSum 5 20 (fun k => (S.filter (fun i => d i - 4 = k)).card) := by
  classical
  unfold degreeSum CAP.packSum
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => by
    simp [ite_mul,degUnit,Nat.sub_lt_of_lt (hd i hi)]

theorem mult_degreeSum (S : Finset Vertex) (d : Vertex → Nat) (hd : ∀ i ∈ S, d i < 20)
    {k : Nat} (hk : k < 20) :
    multiplicity (degreeSum S d) k = (S.filter fun i => d i-4=k-4).card := by
  rw [degreeSum_slots S d hd]
  have b (x : Nat) : (S.filter (fun i => d i - 4 = x)).card < 2^5 :=
    (Finset.card_le_univ _).trans_lt (by decide)
  simpa [CAP.slot_eq,multiplicity,degUnit] using CAP.slot_packSum 5 20 _ (fun j _ => b j) (k-4) (by omega)

theorem present {S : Finset Vertex} {d : Vertex → Nat} (hd : ∀ i ∈ S, d i < 20)
    {i : Vertex} (hi : i ∈ S) :
    multiplicity (degreeSum S d) (d i) ≠ 0 := by
  rw [mult_degreeSum S d hd (hd i hi)]
  exact Finset.card_ne_zero.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩

theorem removeUnit {S : Finset Vertex} {d : Vertex → Nat} {i : Vertex} (hi : i ∈ S) :
    degreeSum S d - degUnit (d i) = degreeSum (S.erase i) d :=
  Nat.sub_eq_of_eq_add (Finset.sum_erase_add _ _ hi).symm

end
end T20.Hull20.Census
