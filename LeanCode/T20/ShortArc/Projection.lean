import T20.ShortArc.Positive
open scoped RealInnerProductSpace
namespace T20.ShortArc
noncomputable section

/-- No positive combination has zero residual along the indicated normal. -/
theorem Clear.exclude {U V' X Z : V} (hu : ‖U‖=1) (hv : ‖V'‖=1)
    (hx : ‖X‖=1) (hz : ‖Z‖=1)
    (test : Clear ⟪U,V'⟫ ⟪U,X⟫ ⟪V',X⟫ ⟪U,Z⟫ ⟪V',Z⟫ ⟪X,Z⟫)
    {a b c h : ℝ} (na : 0≤a) (nb : 0≤b) (nh : 0≤h) (nz : 0<b+h)
    (eq : a • U + b • V' + c • Z = h • X) : False := by
  have zero : a • U + b • V' - h • X = (-c) • Z := by rw [← eq]; module
  have e : ⟪a • U + b • V' - h • X,a • U + b • V' - h • X⟫ =
      ⟪a • U + b • V' - h • X,Z⟫^2 := by
    rw [zero,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hz]
    ring
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu,hv,hx,
    real_inner_comm U V',real_inner_comm U X,real_inner_comm V' X] at e
  have hpos := test a b h na nb nh nz
  unfold residual at hpos
  linarith only [e,hpos]

#print axioms Clear.exclude
end
end T20.ShortArc
