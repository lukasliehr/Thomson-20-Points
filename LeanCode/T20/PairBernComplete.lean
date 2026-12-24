import T20.PairBernIntervals
import T20.PairBernLayer2
import T20.PairBernLayer3
import T20.PairBernLayer4
import T20.PairBernLayer5
import T20.PairBernLayer6
import T20.PairLinear
import T20.PairFloor
namespace T20.Pair.Bern
open Finset T20.Pair
theorem all_tables (d : Nat) (s : Fin 12) (hd : 2 ≤ d) (hd' : d ≤ 6) : flatCheck d s = true := by
  interval_cases d
  · exact layer2 s
  · exact layer3 s
  · exact layer4 s
  · exact layer5 s
  · exact layer6 s

theorem verified_model (d : Nat) (s : Fin 12) (hd : 2 ≤ d) (hd' : d ≤ 6) (t r : ℝ)
    (lo : ((productBand s).1:ℝ) ≤ t) (hi : t ≤ ((productBand s).2:ℝ)) (nn : 0 ≤ r) (ch : r^2=2-2*t) :
    ∃ k<2^d, Nonempty (Model d s k r) := by
  obtain ⟨hr,k,hk,u,v,hu,hv,hs,he⟩ := segment_of_band d s t r lo hi nn ch
  exact ⟨k,hk,⟨model (from_all (all_tables d s hd hd') k (Nat.zero_le _) (by simpa using hk)) r u v hr hu hv hs he⟩⟩

private theorem at_model {d s k} {r : ℝ} (M : Model d s k r) (g : Fin 7 → ℤ) (fee : ℤ)
    (paid : ∀ j : Fin 14, fee ≤ (∑ i, g i*qdigit ((tables d)[7*s+i.val]!) k j.val) + ∑ i, min 0 (g i)) :
    (fee:ℝ) ≤ ∑ i, (g i:ℝ) * (2^26*(numerator i r/r)) := by
  let row (j : Fin 14) := ∑ i, (g i:ℝ) * M.coeff i j
  have hlo (j : Fin 14) : (fee:ℝ) ≤ row j := by
    have p : (fee:ℝ) ≤ (∑ i, (g i:ℝ)*(qdigit ((tables d)[7*s+i.val]!) k j.val:ℝ)) + ∑ i, ((min 0 (g i) : ℤ):ℝ) := by exact_mod_cast paid j
    rw [← sum_add_distrib] at p
    exact p.trans (sum_le_sum fun i _ => T20.PairFloor.signedLower (g i) _ _ (M.lower i j) (M.upper i j).le)
  calc
    (fee:ℝ) ≤ ∑ j, M.weight j * row j := T20.PairFloor.cellLower M.weight row fee M.nonneg M.total hlo
    _ = _ := by
      simp only [row,mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← M.average i, mul_sum]
      exact sum_congr rfl fun j _ => by ring

theorem physical_bound (d : Nat) (s : Fin 12) (hd : 2 ≤ d) (hd' : d ≤ 6) (t r : ℝ)
    (lo : ((productBand s).1:ℝ) ≤ t) (hi : t ≤ ((productBand s).2:ℝ)) (nn : 0 ≤ r) (ch : r^2=2-2*t) :
    ∀ (g : Fin 7 → ℤ) (fee : ℤ), (∀ j<14*2^d, fee ≤ linearValue
      (fun i : Fin 7 => (tables d)[7*s.val+i.val]!) g (∑ i, min 0 (g i)) j) →
    (fee:ℝ) ≤ ∑ i, (g i:ℝ) * (2^26*(numerator i r/r)) := by
  intro g fee paid
  obtain ⟨k,hk,⟨M⟩⟩ := verified_model d s hd hd' t r lo hi nn ch
  apply at_model M g fee
  intro j
  have pj := paid (14*k+j.val) (by have := j.isLt; omega)
  convert pj using 1
  simp only [linearValue,qdigit,mul_sub,sum_sub_distrib,← sum_mul]
  ring
#print axioms physical_bound
end T20.Pair.Bern
