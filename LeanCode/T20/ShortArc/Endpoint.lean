import T20.ShortArc.Side
open scoped RealInnerProductSpace
noncomputable section
namespace T20.ShortArc
open GeometryStrongReduction GeometryStrongCrossing

theorem endpoint {u z x y : V} (hu : ‖u‖=1) (hz : ‖z‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {k s C : ℝ} (hk : 1≤k) (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : C ∈ Set.Icc (0:ℝ) 1)
    (hcross : mix x y C = k • mix u z s) (hshort : ⟪x,y⟫ ≤ 0.425) (caps : SideCaps u z x y)
    (huz : ⟪u,z⟫ ∈ Set.Icc (0.435:ℝ) 0.445) (a b : Bool) :
    floorSide ⟪u,z⟫ ≤ ⟪point u z a,point x y b⟫ := by
  have hp : 0.7125 ≤ (1+⟪u,z⟫)/2 := by linarith only [huz.1]
  have d := inputs_at hp hu hz hx hy hk hs hc hcross hshort (caps.side true true)
    (caps.meanAtX true) (caps.meanAtU true) le_rfl
  obtain ⟨lt,lo⟩ := side_affine huz hc.1 d
  have pos : 0 < (1-C)/2 := by linarith only [lt]
  have m : (1-C)/2 ≤ mass C b := by
    cases b <;> simp [mass]
    linarith only [hc.1]
  have top : mass C b ≤ 1 := by cases b <;> simp [mass] <;> linarith only [hc.1,hc.2]
  have low : 0 ≤ (1+⟪u,z⟫)/2-(1-(1+⟪u,z⟫)/2)*s := by
    linarith only [hp,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hp)]
  have ex := endpoint_lower hu hz hs.1 a
  have st := mul_le_mul_of_nonneg_left (caps.side a (!b)) (sub_nonneg.mpr top)
  have e := mix_inner (point u z a) x y C b
  rw [hcross,real_inner_smul_right] at e
  apply lo.trans
  apply sub_le_comm.mp
  apply (le_div_iff₀ pos).mpr
  linarith only [ex,e,st,mul_nonneg (sub_nonneg.mpr hk) (low.trans ex),
      mul_le_mul_of_nonneg_left m (sub_nonneg.mpr (caps.side a b))]

#print axioms endpoint
end T20.ShortArc
