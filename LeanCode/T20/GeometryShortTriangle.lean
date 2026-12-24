import T20.SepAnchors

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryShortTriangle

theorem weight_squares {p q r : ℝ} (h : p+q+r=1) : 1/3 ≤ p^2+q^2+r^2 := by
  have hh : (p+q+r)^2 = 1 := by rw [h]; norm_num
  nlinarith only [hh,sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (r-p)]

/-- A normalized nonnegative combination on a contact triangle cannot be an
additional label when all three of its products obey the separation cap. -/
theorem empty {x y z v : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (hv : ‖v‖=1)
    (hxy : 0.425 ≤ ⟪x,y⟫) (hxz : 0.425 ≤ ⟪x,z⟫) (hyz : 0.425 ≤ ⟪y,z⟫)
    (hvx : ⟪x,v⟫ ≤ 0.778) (hvy : ⟪y,v⟫ ≤ 0.778) (hvz : ⟪z,v⟫ ≤ 0.778)
    {p q r k : ℝ} (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hs : p+q+r=1)
    (hk : 0≤k) : p • x+q • y+r • z ≠ k • v := by
  intro he
  have hn := congrArg (fun w : V => ⟪w,w⟫) he
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at hn
  simp only [real_inner_self_eq_norm_sq,hx,hy,hz,hv,real_inner_comm y x,real_inner_comm z x,real_inner_comm z y] at hn
  have h := congrArg (fun w : V => ⟪w,v⟫) he
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv] at h
  have hb : k ≤ 0.778 := by
    linarith only [hs,h,mul_le_mul_of_nonneg_left hvx hp,mul_le_mul_of_nonneg_left hvy hq,mul_le_mul_of_nonneg_left hvz hr]
  rw [real_inner_comm x y,real_inner_comm x z,real_inner_comm y z] at hn
  have hsum : (p+q+r)^2=1 := by rw [hs]; norm_num
  nlinarith only [hn, hsum, weight_squares hs, mul_self_le_mul_self hk hb,
    mul_le_mul_of_nonneg_left hxy (mul_nonneg hp hq),mul_le_mul_of_nonneg_left hxz (mul_nonneg hp hr),
    mul_le_mul_of_nonneg_left hyz (mul_nonneg hq hr)]

end T20.GeometryShortTriangle
