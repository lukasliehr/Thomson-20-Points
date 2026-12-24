import T20.MarkedRows
import T20.MarkedRank
import T20.ReferenceHull
namespace T20.Marked
open Finset T20.ReferenceHull
noncomputable section
set_option maxRecDepth 20000
def witness : Fin 11 → Mark := ![markW25, markW21, markT24, markV23, markV22, markZ23, markZ24, markZ25, markA22, markB42, markC20]
def orbitId : Fin 11 → Nat := ![25, 21, 24, 23, 22, 23, 24, 25, 22, 20, 20]
def floorMilli : Fin 11 → Nat := ![535, 504, 502, 520, 452, 567, 580, 613, 525, 432, 466]
def requirements : Fin 11 → Fin 6 → Nat := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 500], ![0, 504, 0, 0, 0, 535], ![0, 504, 0, 0, 502, 535], ![0, 504, 0, 497, 502, 535], ![0, 504, 452, 520, 502, 535], ![0, 504, 452, 520, 502, 535], ![0, 504, 452, 520, 502, 535], ![0, 504, 452, 560, 580, 585], ![0, 504, 525, 567, 580, 613], ![425, 504, 525, 567, 580, 613]]
theorem costs (r : Fin 11) (t : ℝ) (lo : ((witness r).lo:ℝ) ≤ t) (hi : t ≤ (floorMilli r:ℝ)/1000) : (ceiling:ℝ) < ((witness r).base:ℝ) + ((1:ℕ):ℝ) * ev (1000*t) (witness r).price := by
  fin_cases r
  · exact wW25_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wW21_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wT24_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wV23_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wV22_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wZ23_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wZ24_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wZ25_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wA22_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wB42_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
  · exact wC20_1_cost t lo (by norm_num [floorMilli,Matrix.cons_val] at hi ⊢; exact hi)
theorem domainWidths : ∀ r : Fin 11, (witness r).lo < (witness r).hi := by decide +kernel

theorem precedes : ∀ (r : Fin 11) (j : Fin 6), 0 < requirements r j →
    ∃ u : Fin 11, u < r ∧ orbitId u = 20+j.val ∧ requirements r j ≤ floorMilli u := by decide +kernel

abbrev Pair := Fin 20 × Fin 20
def orbitPairs (k : Nat) : Finset Pair :=
  univ.filter fun e => e.1 < e.2 ∧ orbit e.1 e.2 = k

theorem orbitSizes : ∀ r : Fin 11, (orbitPairs (orbitId r)).card = (witness r).count := by decide +kernel

def HasFloor (t : Pair → ℝ) (k milli : Nat) := ∀ i ∈ orbitPairs k, (milli:ℝ)/1000 < t i
def Earlier (t : Pair → ℝ) (r : Fin 11) :=
  ∀ j : Fin 6, 0 < requirements r j → HasFloor t (20+j.val) (requirements r j)

def Comparison (m : Mark) (O : Finset Pair) (t : Pair → ℝ) (E : ℝ) :=
  (∀ e ∈ O, (m.lo:ℝ) ≤ t e ∧ t e ≤ (m.hi:ℝ)) ∧
  (m.base:ℝ) + ∑ e ∈ O, ev (1000*t e) m.price ≤ E

theorem force_floors (t : Pair → ℝ) (E : ℝ) (upper : E ≤ (ceiling:ℝ))
    (comparisons : ∀ r : Fin 11, Earlier t r → Comparison (witness r) (orbitPairs (orbitId r)) t E) :
    ∀ r : Fin 11, HasFloor t (orbitId r) (floorMilli r) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    have prior : Earlier t r := by
      intro j hj
      obtain ⟨u,hu,he,hf⟩ := precedes r j hj
      rw [← he]
      intro e he
      exact lt_of_le_of_lt (by exact_mod_cast (div_le_div_of_nonneg_right (show (requirements r j:ℝ) ≤ floorMilli u by exact_mod_cast hf) (by norm_num : 0 ≤ (1000:ℝ)))) (ih u hu e he)
    obtain ⟨box,budget⟩ := comparisons r prior
    have small := rank_bound _ E _ t 1 (by decide) _ box (domainWidths r) (costs r) budget upper
    intro e he
    by_contra! h
    have hx : e ∈ (orbitPairs (orbitId r)).filter (fun j => t j ≤ (floorMilli r:ℝ)/1000) := mem_filter.mpr ⟨he,h⟩
    have := card_pos.mpr ⟨e,hx⟩
    omega

def lastFloor : Fin 6 → Nat := ![466,504,525,567,580,613]
def a45Floor : Fin 6 → Nat := ![450,504,500,560,580,585]

theorem lastRows : ∀ j : Fin 6, ∃ r : Fin 11, orbitId r = 20+j.val ∧
    lastFloor j = floorMilli r ∧ a45Floor j ≤ lastFloor j ∧ 466 ≤ lastFloor j := by decide +kernel

theorem contacts_after_marks (t : Pair → ℝ) (E : ℝ) (upper : E ≤ (ceiling:ℝ))
    (comparisons : ∀ r : Fin 11, Earlier t r → Comparison (witness r) (orbitPairs (orbitId r)) t E) :
    ∀ j : Fin 6, HasFloor t (20+j.val) (lastFloor j) ∧ HasFloor t (20+j.val) (a45Floor j)
      ∧ HasFloor t (20+j.val) 466 := by
  intro j
  obtain ⟨r,he,hf,ha,hb⟩ := lastRows j
  have h := force_floors t E upper comparisons r
  rw [he,← hf] at h
  refine ⟨h,fun e he => ?_,fun e he => ?_⟩
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)).trans_lt (h e he)
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num)).trans_lt (h e he)

#print axioms contacts_after_marks
end
end T20.Marked

