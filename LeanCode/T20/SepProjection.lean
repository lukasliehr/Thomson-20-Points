import T20.SepModes

/-! Projections of the witness record and the costs after squaring. -/
open Real
noncomputable section
namespace T20.Separation

theorem linear_add (p q : Support) (t u v : ℝ) :
    (p.add q).linear t u v = p.linear t u v + q.linear t u v := rfl

theorem cost_add (p q : Support) (t : ℝ) :
    (p.add q).cost t = p.cost t + q.cost t := rfl

theorem linear_atom (m : ℕ) (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (w : ℝ → ℝ) (t u v : ℝ) :
    (atom m f d hd w).linear t u v = w t * (f u * radial u v m) := rfl

theorem cost_atom (m : ℕ) (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (w : ℝ → ℝ) (t : ℝ) : (atom m f d hd w).cost t = (w t)^2 / (2*d) := rfl

theorem square_weight (n m : ℕ) (c t : ℝ) (hl : -1 < t) (hu : t < 1) :
    (c * (√((1+t)/2))^n * (√((1-t)/2))^m)^2 =
      c^2 * ((1+t)/2)^n * ((1-t)/2)^m := by
  rw [mul_pow, mul_pow, pow_right_comm _ n 2, pow_right_comm _ m 2,
    Real.sq_sqrt (by linarith : 0 ≤ (1+t)/2), Real.sq_sqrt (by linarith : 0 ≤ (1-t)/2)]

end T20.Separation
