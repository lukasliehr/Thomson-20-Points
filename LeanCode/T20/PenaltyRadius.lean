import T20.GramDistance
namespace T20
open scoped BigOperators
private theorem penalty_radius {E : ℝ} {G : Type*} [SeminormedAddCommGroup G] {x τ P : G} {rate lower radius : ℝ}
    (hr : 0 < rate) (ht : 0 ≤ radius) (hE : E ≤ 150.881568334)
    (hlo : lower ≤ E - rate * ‖x-τ‖^2)
    (hgap : 150.881568334 - lower < rate * radius^2)
    (hc : ‖τ-P‖ < 1/(10:ℝ)^9) : ‖x-P‖ < radius + 1/(10:ℝ)^9 := by
  have h : ‖x-τ‖ < radius := by
    by_contra! hn
    have hs := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (norm_nonneg _)).2 hn) hr.le
    linarith only [hs,hlo,hgap,hE]
  have triangle := dist_triangle x τ P
  simpa only [dist_eq_norm] using triangle.trans_lt (show dist x τ + dist τ P < radius+1/(10:ℝ)^9 by simpa only [dist_eq_norm] using add_lt_add h hc)

theorem a45_radius (Y : Config) (τ : Local.GramSpace)
    (hE : energy Y ≤ 150.881568334)
    (hc : ‖τ-Local.gramVector Numeric.referenceConfig‖ < 1/(10:ℝ)^9)
    (penalty : 150.881533082532498892 ≤ energy Y - 0.0003*‖Local.gramVector Y - τ‖^2) :
    Local.gramDistance Y Numeric.referenceConfig < 0.342791 := by
  have h := penalty_radius (radius := 0.342790999) (by norm_num) (by norm_num) hE penalty (by norm_num) hc
  change ‖Local.gramVector Y-Local.gramVector Numeric.referenceConfig‖ < _
  exact h.trans_le (by norm_num)

theorem r8c_radius (Y : Config) (τ : Local.GramSpace)
    (hE : energy Y ≤ 150.881568334)
    (hc : ‖τ-Local.gramVector Numeric.referenceConfig‖ < 1/(10:ℝ)^9)
    (penalty : 150.881568327600213190 ≤ energy Y - 0.0002*‖Local.gramVector Y - τ‖^2) :
    Local.gramDistance Y Numeric.referenceConfig < 0.005658 := by
  have h := penalty_radius (radius := 0.005657999) (by norm_num) (by norm_num) hE penalty (by norm_num) hc
  change ‖Local.gramVector Y-Local.gramVector Numeric.referenceConfig‖ < _
  exact h.trans_le (by norm_num)
#print axioms r8c_radius
end T20
