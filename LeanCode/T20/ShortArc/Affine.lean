import T20.ShortArc.Bounds
import T20.GeometryStrongSides
namespace T20.ShortArc
open GeometryStrongCrossing
noncomputable section

/-- A uniform side bound for every missing product in [0.435, 0.445].
The only imbalance estimates needed are a tangent and a quadratic remainder. -/
theorem side_affine {m s C : ℝ} (hm : m ∈ Set.Icc (0.435:ℝ) 0.445)
    (nonneg : 0 ≤ C) (d : RealInputs ((1+m)/2) s C) :
    C < 1 ∧ floorSide m ≤
      0.778 - (0.778-(1+m)/2 + (1-(1+m)/2)*s)/((1-C)/2) := by
  have ns := d.imbalance.1
  have ss := d.imbalance.2
  have dr : 0 ≤ m-0.435 := sub_nonneg.mpr hm.1
  have delta := mul_nonneg dr (show 0 ≤ 0.0625-s^2 by
    linarith only [mul_self_le_mul_self ns ss.le])
  have rad : 0.7175+0.46875*(m-0.435)+0.2825*s^2 ≤
      (1+m)/2+(1-(1+m)/2)*s^2 := by linarith only [delta]
  have lin : C ≤ 0.189 + 0.27*(0.1366-s) - 1.8*(m-0.435) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-(0.765+0.013*s) by linarith only [ss])
    linarith only [d.upper,rad,sq_nonneg (s-79386466/572020000),mul_nonneg dr ns,dr]
  have small : s ≤ 0.1366 - 5*(m-0.435) := by
    by_contra! big
    have top : C ≤ 0.189 := by linarith only [big,lin,dr]
    linarith only [rad,d.radius,mul_self_le_mul_self nonneg top,
      sq_nonneg (s-0.1366),big,dr]
  have lt : C < 1 := by linarith only [lin,ns,dr]
  refine ⟨lt,?_⟩
  rw [le_sub_comm,div_le_iff₀ (by linarith only [lt] : 0 < (1-C)/2)]
  unfold floorSide
  have ch : C ≤ 0.189 + 0.27*(0.1366-s) := by linarith only [lin,dr]
  have pos : 0 ≤ 0.245-3*(m-0.435) := by linarith only [hm.2]
  linarith only [mul_le_mul_of_nonneg_left ch pos,small,dr,mul_nonneg dr ns,
    mul_nonneg dr (by linarith only [small,dr] : 0 ≤ 0.1366-s)]

#print axioms side_affine
end
end T20.ShortArc
