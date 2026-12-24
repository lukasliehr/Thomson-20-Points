import T20.SepBernRoot
import T20.SepBernTree

namespace T20.Bern
open CAP CAP.Bernstein

/-- Reusing the same three affine parameters, both homogeneous arrays
must follow the same path through the bisection tree. -/
theorem check_sound (P : Params) (X Y : ℕ) (t : Cut) (h : check P X Y t = true)
    (x1 x2 x3 : ℝ)
    (h1 : ((P.c1 : ℝ) - P.o1) / P.q1 ≤ x1) (h1' : x1 ≤ ((P.c1 : ℝ) + P.w1 - P.o1) / P.q1)
    (h2 : ((P.c2 : ℝ) - P.o2) / P.q2 ≤ x2) (h2' : x2 ≤ ((P.c2 : ℝ) + P.w2 - P.o2) / P.q2)
    (h3 : ((P.c3 : ℝ) - P.o3) / P.q3 ≤ x3) (h3' : x3 ≤ ((P.c3 : ℝ) + P.w3 - P.o3) / P.q3)
    (hd : pEval P Y x1 x2 x3 ≤ 0) : 0 ≤ pEval P X x1 x2 x3 :=
  let ⟨hxy, ht⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hxy
  let ⟨hp, hq1, hq2, hq3, _⟩ := rootOk_eq P X hx
  let ⟨t1, t1a, t1b, e1⟩ := exists_t P.c1 P.w1 P.o1 P.q1 hq1 x1 h1 h1'
  let ⟨t2, t2a, t2b, e2⟩ := exists_t P.c2 P.w2 P.o2 P.q2 hq2 x2 h2 h2'
  let ⟨t3, t3a, t3b, e3⟩ := exists_t P.c3 P.w3 P.o3 P.q3 hq3 x3 h3 h3'
  have hv : ∀ a : ℕ, 0 ≤ (if a = 0 then t1 else if a = 1 then t2 else t3) := by
    intro a
    split_ifs <;> assumption
  have hu : ∀ a : ℕ, 0 ≤ 1 - (if a = 0 then t1 else if a = 1 then t2 else t3) := by
    intro a
    split_ifs <;> linarith
  le_of_not_gt fun he =>
    valid_safe P hp t _ _ ht _ _ hu hv
      (root_bad P X hx x1 x2 x3 t1 t2 t3 e1 e2 e3 true he.le (fun _ => he))
      (root_bad P Y hy x1 x2 x3 t1 t2 t3 e1 e2 e3 false hd (fun eq => by contradiction))

end T20.Bern

#print axioms T20.Bern.check_sound

