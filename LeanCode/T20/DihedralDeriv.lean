import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import T20.GridCosine
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace T20.Dihedral
noncomputable section
def step : ℝ := 1/(0.778-0.273608)
def zeta (x : ℝ) := (0.778-x)*step
def rad (x : ℝ) := (Real.sqrt (2-2*x))⁻¹
def lin (x y z : ℝ) := 1+x-y-z
def val (n : Nat) (x y z : ℝ) := zeta x^n * lin x y z * rad y * rad z

theorem val_cos (n : Nat) (x y z : ℝ) :
    val n x y z = Support8.edgeWeight x^n * Support8.chordCos x y z := by
  unfold val Support8.edgeWeight Support8.chordCos zeta step lin rad
  rw [← div_eq_mul_inv]; ring

theorem rad_deriv {y : ℝ} (hy : y<1) : HasDerivAt rad (rad y ^ 3) y := by
  have a : 0<2-2*y := by linarith
  have root := Real.sqrt_pos.mpr a
  have inside : HasDerivAt (fun t : ℝ => 2-2*t) (0-2*1) y := (hasDerivAt_const y (2:ℝ)).sub ((hasDerivAt_id y).const_mul 2)
  apply ((inside.sqrt a.ne').fun_inv root.ne').congr_deriv
  unfold rad; field_simp <;> ring

private theorem zeta' (x : ℝ) : HasDerivAt zeta (-step) x := by
  apply (((hasDerivAt_const x (0.778:ℝ)).sub (hasDerivAt_id x)).mul_const step).congr_deriv
  ring

def x1 (n : Nat) (x y z : ℝ) := ((n:ℝ)*zeta x^(n-1)*(-step)*lin x y z+zeta x^n)*rad y*rad z
def x2 (n : Nat) (x y z : ℝ) := ((n:ℝ)*(n-1:Nat)*step^2*zeta x^(n-2)*lin x y z-2*n*step*zeta x^(n-1))*rad y*rad z
theorem derivX (n : Nat) (x y z : ℝ) : HasDerivAt (fun t => val n t y z) (x1 n x y z) x := by
  have q := (zeta' x).pow n
  have h : HasDerivAt (fun t => lin t y z) 1 x := by simpa [lin] using (((hasDerivAt_id x).const_add 1).sub_const y).sub_const z
  convert ((q.mul h).mul_const (rad y)).mul_const (rad z) using 1 <;> first | rfl | (unfold x1; simp only [Pi.pow_apply]; ring)
theorem derivX2 (n : Nat) (x y z : ℝ) : HasDerivAt (fun t => x1 n t y z) (x2 n x y z) x := by
  have h : HasDerivAt (fun t => lin t y z) 1 x := by simpa [lin] using (((hasDerivAt_id x).const_add 1).sub_const y).sub_const z
  have d := (((((((zeta' x).pow (n-1)).const_mul (n:ℝ)).mul_const (-step)).mul h).add ((zeta' x).pow n)).mul_const (rad y)).mul_const (rad z)
  convert d using 1 <;> first | rfl | (unfold x2; simp only [Pi.pow_apply]; rw [show n-1-1=n-2 by omega]; ring)

def y1 (n : Nat) (x y z : ℝ) := zeta x^n * (-rad y + lin x y z * rad y^3)*rad z
def y2 (n : Nat) (x y z : ℝ) := zeta x^n * (3*lin x y z-4*(1-y))*rad y^5*rad z
theorem derivY (n : Nat) (x y z : ℝ) (hy : y<1) : HasDerivAt (fun t => val n x t z) (y1 n x y z) y := by
  have h : HasDerivAt (fun t => lin x t z) (-1) y := by
    simpa [lin] using (((hasDerivAt_const y (1+x)).sub (hasDerivAt_id y)).sub_const z)
  convert (((h.const_mul (zeta x^n)).mul (rad_deriv hy)).mul_const (rad z)) using 1 <;> first | rfl | (unfold y1; ring)
theorem derivY2 (n : Nat) (x y z : ℝ) (hy : y<1) : HasDerivAt (fun t => y1 n x t z) (y2 n x y z) y := by
  have h : HasDerivAt (fun t => lin x t z) (-1) y := by
    simpa [lin] using (((hasDerivAt_const y (1+x)).sub (hasDerivAt_id y)).sub_const z)
  have d := (((rad_deriv hy).neg.add (h.mul ((rad_deriv hy).pow 3))).const_mul (zeta x^n)).mul_const (rad z)
  have a : 0<2-2*y := by linarith
  have id : (2-2*y)*(rad y)^2 = 1 := by
    unfold rad; rw [inv_pow,Real.sq_sqrt a.le,mul_inv_cancel₀ a.ne']
  convert d using 1 <;> first | rfl | (unfold y2; simp only [Pi.pow_apply]; linear_combination (norm := ring_nf) -2*zeta x^n*rad y^3*rad z*id)
theorem val_swap (n : Nat) (x y z : ℝ) : val n x y z=val n x z y := by unfold val lin; ring
#print axioms derivX2
#print axioms derivY2
end
end T20.Dihedral
