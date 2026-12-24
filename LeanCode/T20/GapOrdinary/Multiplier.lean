import T20.GapOrdinary.Pulse

/-! Packed products by a single multi-affine Bernstein multiplier. -/
noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Finset

def bit (i d : ℕ) := i / 2^d % 2
theorem small (i d : ℕ) : bit i d < 2 := Nat.mod_lt _ (by decide)

def displacement (n i : ℕ) := encode (n+2) (bit i 0) (bit i 1) (bit i 2)

def lifted (n : ℕ) (q f : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range 8, q i * push n (bit i 0) (bit i 1) (bit i 2) f j

def octet (f : ℕ → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem octet_sum (f : ℕ → ℕ) : octet f = ∑ i ∈ range 8, f i := by
  simp only [octet, sum_range_succ, sum_range_zero, zero_add]

theorem shift (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

def factor (n w : ℕ) (q : ℕ → ℕ) :=
  octet (fun i => Nat.shiftLeft (q i) (w * displacement n i))

def amount (q : ℕ → ℕ) (u v : ℕ → ℝ) :=
  ∑ i ∈ range 8, (q i:ℝ) *
   (hw 1 (u 0) (v 0) (bit i 0) * hw 1 (u 1) (v 1) (bit i 1) *
    hw 1 (u 2) (v 2) (bit i 2))

variable {n w depth : ℕ} {f : ℕ → ℕ}

theorem pack_lifted (hn : n+1 ≤ 2^depth) (hn2 : (n+1)*(n+1) ≤ 2^depth)
    (hf : ∀ j < cube n, f j < 2^w) (q : ℕ → ℕ) :
    packSum w (cube (n+1)) (lifted n q f) =
      factor n w q * expand w (n+1) depth (packSum w (cube n) f) := by
  unfold lifted factor
  simp only [octet_sum, shift, displacement, packSum_sum, packSum_mul,
    sum_mul, pack_push (small _ 0) (small _ 1) (small _ 2) hn hn2 hf]
  exact sum_congr rfl fun i _ => by ring

theorem phi_lifted (u v : ℕ → ℝ) (f q : ℕ → ℕ) :
    Phi (n+2) (hwω (n+1) u v) (lifted n q f) =
      amount q u v * Phi (n+1) (hwω n u v) f := by
  unfold lifted amount
  simp only [phi_sum, Phi_smul, sum_mul,
    phi_push (small _ 0) (small _ 1) (small _ 2)]
  exact sum_congr rfl fun i _ => by ring

theorem amount_nonneg (q : ℕ → ℕ) (u v : ℕ → ℝ) (hu : ∀ i,0 ≤ u i) (hv : ∀ i,0 ≤ v i) :
    0 ≤ amount q u v := by
  refine sum_nonneg fun i _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (hu 0) _) (pow_nonneg (hv 0) _))
      (mul_nonneg (pow_nonneg (hu 1) _) (pow_nonneg (hv 1) _)))
    (mul_nonneg (pow_nonneg (hu 2) _) (pow_nonneg (hv 2) _)))

theorem constant_amount (p : ℕ) (u v : ℕ → ℝ) :
    amount (fun _ => p) u v = (p:ℝ) * ((u 0 + v 0) * (u 1 + v 1) * (u 2 + v 2)) := by
  norm_num [amount, bit, hw, sum_range_succ]
  ring

theorem bound_sum {m max : ℕ} (t : ℕ → ℕ) (h : ∀ i < m, t i ≤ max) :
    ∑ i ∈ range m, t i ≤ m * max := by
  simpa only [sum_const, card_range, smul_eq_mul]
    using (sum_le_sum (s:=range m) (fun i hi => h i (mem_range.mp hi)))

theorem bound_push {top : ℕ} (h : ∀ j < cube n, f j ≤ top) (a b c t : ℕ) :
    push n a b c f t ≤ (n+1)*((n+1)*((n+1)*top)) :=
  bound_sum _ fun k hk => bound_sum _ fun j hj => bound_sum _ fun i hi =>
    by
      unfold pulse
      split <;> first | exact Nat.zero_le _ | exact h _ (encode_lt hi hj hk)

def budget (n top : ℕ) (q : ℕ → ℕ) :=
  octet (fun i => q i * ((n+1)*((n+1)*((n+1)*top))))

theorem bound_lifted {top : ℕ} (h : ∀ j < cube n, f j ≤ top) (q : ℕ → ℕ) (j : ℕ) :
    lifted n q f j ≤ budget n top q := by
  rw [budget, octet_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (bound_push h _ _ _ _)

#print axioms pack_lifted
#print axioms phi_lifted
end T20.GapOrdinary.Raise
