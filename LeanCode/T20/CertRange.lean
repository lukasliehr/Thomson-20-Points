import Mathlib
namespace T20.CertRange
structure R where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr
namespace R
def Holds (r : R) (x : ℝ) : Prop := (r.lo:ℝ) ≤ x ∧ x ≤ (r.hi:ℝ)
def pt (v : ℚ) : R := ⟨v,v⟩
def add (a b : R) : R := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : R) : R := ⟨a.lo-b.hi,a.hi-b.lo⟩
def mul (a b : R) : R :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def pow (a : R) : ℕ → R
  | 0 => pt 1
  | n+1 => (a.pow n).mul a
theorem pt_sound (v : ℚ) : (pt v).Holds (v:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_sound {a b : R} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.add b).Holds (x+y) := by simpa only [Holds,add,Rat.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
theorem sub_sound {a b : R} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.sub b).Holds (x-y) := by simpa only [Holds,sub,Rat.cast_sub] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)
private theorem endpoints {a b x : ℝ} (l : a ≤ x) (u : x ≤ b) (z : ℝ) :
    min (a*z) (b*z) ≤ x*z ∧ x*z ≤ max (a*z) (b*z) := by
  by_cases h : 0 ≤ z
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right l h),(mul_le_mul_of_nonneg_right u h).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right u (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right l (le_of_not_ge h)).trans (le_max_left ..)⟩

theorem mul_sound {a b : R} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  have h₀ := endpoints h.1 h.2 y
  have l := endpoints k.1 k.2 (a.lo:ℝ)
  have u := endpoints k.1 k.2 (a.hi:ℝ)
  simp only [mul_comm _ (a.lo:ℝ)] at l
  simp only [mul_comm _ (a.hi:ℝ)] at u
  unfold Holds mul
  push_cast
  exact ⟨(min_le_min l.1 u.1).trans h₀.1,h₀.2.trans (max_le_max l.2 u.2)⟩
theorem pow_sound {a : R} {x : ℝ} (h : a.Holds x) (n : ℕ) : (a.pow n).Holds (x^n) := by
  induction n with
  | zero => simpa [pow] using pt_sound 1
  | succ n ih => simpa [pow,pow_succ] using mul_sound ih h
end R
end T20.CertRange
