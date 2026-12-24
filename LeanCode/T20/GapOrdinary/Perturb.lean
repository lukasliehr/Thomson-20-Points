import T20.GapOrdinary.Force

noncomputable section
namespace T20.GapOrdinary.Enclose
open Gap

def coefficient (w : Witness) (a b c : ℝ) :=
  (2-2*a - 2 * (multiplier w a * (1-a*a)))/18 -
    multiplier w b * (c-b*a) - multiplier w c * (b-c*a)

theorem unit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : |point x| ≤ 1 := by
  have e := range h
  exact abs_le.mpr ⟨e.1,by linarith [e.2]⟩

theorem part {k a b c : ℝ} (hk : |k| ≤ 1/6) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) : |k * (a-b*c)| ≤ 1/3 := by
  have h : |a-b*c| ≤ 2 := by
    have h1 := abs_sub a (b*c)
    rw [abs_mul] at h1
    linarith [mul_le_mul hb hc (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  rw [abs_mul]
  exact (mul_le_mul hk h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem bounded {w : Witness} (hs : Small w) {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |coefficient w (point x) (point y) (point z)| ≤ 1 := by
  have h := abs_le.mp (unit hx)
  have h1 := abs_le.mp (part (hs x hx) (by norm_num : |(1:ℝ)| ≤ 1) (unit hx) (unit hx))
  have h2 := abs_le.mp (part (hs y hy) (unit hz) (unit hy) (unit hx))
  have h3 := abs_le.mp (part (hs z hz) (unit hy) (unit hz) (unit hx))
  unfold coefficient
  rw [abs_le]
  constructor <;> linarith

theorem fee {w : Witness} (hs : Small w) {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (value x - f (point x)^3) * coefficient w (point x) (point y) (point z) ≤ error := by
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_mul (accurate hx) (bounded hs hx hy hz) (abs_nonneg _) error_pos.le).trans
    (le_of_eq (mul_one _))

def termAt (w : Witness) (a b c v : ℝ) :=
  root w a b c + multiplier w a * (v * (c-a*b))

def pairAt (w : Witness) (a v : ℝ) :=
  (2-2*a)*v - (termAt w a a 1 v + termAt w a a 1 v) - 2*zonal w a

def slackAt (w : Witness) (a b c r s t : ℝ) :=
  (pairAt w a r + pairAt w b s + pairAt w c t)/18 -
    (termAt w a b c s + termAt w b a c r + termAt w a c b t +
      termAt w c a b r + termAt w b c a t + termAt w c b a s) -
    (bound w + τ w + 20 * mass w / 1140 + 3*error)

theorem exact_pair {w : Witness} {x : ℝ} (h : x ∈ Set.Icc (-1:ℝ) 0.778) :
    pairAt w x (f x ^ 3) = pair w x := by
  have e : (2-2*x) * f x ^ 3 = f x := by
    rw [pow_succ, ← mul_assoc, power h, one_mul]
  rw [pairAt, e]
  rfl

set_option maxHeartbeats 1500000 in
theorem adjust (w : Witness) (a b c r s t : ℝ) :
    slackAt w a b c r s t =
      slackAt w a b c (f a^3) (f b^3) (f c^3) +
      (r-f a^3)*coefficient w a b c + (s-f b^3)*coefficient w b a c +
       (t-f c^3)*coefficient w c a b := by
  unfold slackAt pairAt termAt coefficient
  ring

theorem surrogate {w : Witness} (hs : Small w) {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    slackAt w (point x) (point y) (point z) (value x) (value y) (value z) ≤
      slack w (point x) (point y) (point z) := by
  rw [adjust, slackAt, exact_pair (range hx), exact_pair (range hy), exact_pair (range hz)]
  unfold slack termAt term
  linarith only [fee hs hx hy hz, fee hs hy hx hz, fee hs hz hx hy]
#print axioms surrogate
end T20.GapOrdinary.Enclose
