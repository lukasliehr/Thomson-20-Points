import T20.GapOrdinary.Radial

/-! Put the most expensive axis in the outer loop of the finite matrix product. -/
noncomputable section
namespace T20.GapOrdinary.Tall
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val circ circ_val)
open Finset Gap

def dotTall (b : Block) (m : Mode) (u v : R) :=
  sumR fun j => (sumR fun i => baseR b m u i * matrixR b i j) * baseR b m v j

theorem dotTall_eq (b : Block) (m : Mode) (u v : R) (x y z : ℝ) :
    (dotTall b m u v).val x y z = (dotR b m u v).val x y z := by
  simp only [dotTall, dotR, sumR_val, R.val_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def coreTall (w : Witness) (a b z u v : R) :=
  sigma 16 fun m =>
    if emptyMode (block w m) m then R.nat 0
    else circ a b z m.val * dotTall (block w m) m u v

theorem coreTall_eq (w : Witness) (a b z u v : R) (x y t : ℝ) :
    (coreTall w a b z u v).val x y t = (core w a b z u v).val x y t := by
  simp only [coreTall,core,sigma_val,apply_ite (fun p : R => p.val x y t),
    R.val_mul,dotTall_eq]

def work (w : Witness) (a b c s : R) :=
  s^3 * coreTall w a b c (argR a) (argR b) + multR w (argR a) * (c - a*b)

theorem work_eq (w : Witness) (a b c s : R) (x y z : ℝ) :
    (work w a b c s).val x y z = (Compact.work w a b c s).val x y z := by
  simp only [work,Compact.work,R.val_add,R.val_mul,coreTall_eq]

#print axioms work_eq
end T20.GapOrdinary.Tall
