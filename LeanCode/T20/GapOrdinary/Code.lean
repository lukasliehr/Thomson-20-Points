import T20.Gap.Slack
import T20.GeometryOuterCrossCode

/-! Exact rational operations shared by the eight zero-common-contact endpoints. -/
noncomputable section
namespace T20.GapOrdinary
open T20.Crossing (R cheb cheb_val)
open T20.Crossing.Code (sigma sigma_val circ circ_val horner horner_val)
open Finset CAP.Wsos Gap T20.Inner

def s52 (z : ℤ) := R.divide (R.int z) (2^52)
@[simp] theorem s52_val (z : ℤ) (a b c : ℝ) : (s52 z).val a b c = (z:ℝ)/2^52 := by
  rw [s52,R.val_div _ _ (show 0 < (2^52:ℕ) by decide),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

def sumR {n : ℕ} (g : Fin n → R) :=
  R.sum (fun j => if h : j < n then g ⟨j,h⟩ else R.nat 0) n

@[simp] theorem sumR_val {n : ℕ} (g : Fin n → R) (a b c : ℝ) :
    (sumR g).val a b c = ∑ j, (g j).val a b c := by
  simpa only [sumR,R.val_sum,apply_dite (fun p : R => p.val a b c),R.val_nat,Nat.cast_zero] using
    (Finset.sum_fin_eq_sum_range (fun j => (g j).val a b c)).symm

def matrixR (b : Block) (i j : Fin b.par.n) :=
  R.divide (R.int (CAP.PSD.gram b.par b.rows i j)) (2^53)

@[simp] theorem matrix_val (b : Block) (i j : Fin b.par.n) (x y z : ℝ) :
    (matrixR b i j).val x y z = b.matrix i j := by
  simp only [matrixR,R.val_div _ _ (show 0 < (2^53:ℕ) by decide),R.val_int,Nat.cast_pow,
    Nat.cast_ofNat, Block.matrix, Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  ring

def baseR (b : Block) (m : Mode) (u : R) (j : Fin b.par.n) :=
  if j.val < b.par.n - (if m.val=0 then 1 else 2) then cheb u j.val else R.nat 0

def dotR (b : Block) (m : Mode) (u v : R) :=
  sumR fun i => baseR b m u i * sumR fun j => matrixR b i j * baseR b m v j

theorem dot_val (b : Block) (m : Mode) {u v : R} {x y z r s : ℝ}
    (hu : u.val x y z = Gap.arg r) (hv : v.val x y z = Gap.arg s) :
    (dotR b m u v).val x y z = pairing b (basis b m r) (basis b m s) := by
  simp only [dotR, baseR, sumR_val, R.val_mul, matrix_val,
    apply_ite (fun p : R => p.val x y z),cheb_val,R.val_nat,Nat.cast_zero,hu,hv,
    pairing,basis,dotProduct,Matrix.mulVec]

def rootR (w : Witness) (a b z u v : R) :=
  sigma 16 fun m => circ a b z m.val * dotR (block w m) m u v

theorem root_val (w : Witness) (a b z : R) {u v : R} {x y t : ℝ}
    (hu : u.val x y t = Gap.arg (a.val x y t)) (hv : v.val x y t = Gap.arg (b.val x y t)) :
    (rootR w a b z u v).val x y t = root w (a.val x y t) (b.val x y t) (z.val x y t) := by
  simp only [rootR,root,sigma_val,R.val_mul,circ_val,dot_val _ _ hu hv]

def multR (w : Witness) (u : R) :=
  sigma 13 fun j => s52 (w.force.getD j.val 0)*cheb u j.val

theorem mult_val (w : Witness) {u : R} {x y z r : ℝ} (hu : u.val x y z = Gap.arg r) :
    (multR w u).val x y z = multiplier w r := by
  simp only [multR,sigma_val,R.val_mul,s52_val,cheb_val,multiplier,hu]

def weightR (w : Witness) (n : ℕ) := s52 (w.leg.getD n 0)

@[simp] theorem weight_val (w : Witness) (n : ℕ) (x y z : ℝ) :
    (weightR w n).val x y z = weight w n := by simp [weightR,weight]


def leg (m : Mode) := Rank.Zonal.leg ⟨m.val,by omega⟩

def legR (m : Mode) (u : R) :=
  R.divide (horner u (leg m).num) (leg m).denominator

@[simp] theorem leg_val (m : Mode) (u : R) (x y z : ℝ) :
    (legR m u).val x y z = (leg m).val (u.val x y z) := by
  rw [legR, R.val_div _ _ (show 0 < (leg m).denominator from Rank.Zonal.leg_denom ⟨m.val,by omega⟩), horner_val, Rank.Zonal.Formula.val]

def zonalR (w : Witness) (u : R) :=
  sigma 16 fun k => weightR w k.val * legR k u

@[simp] theorem zonal_val (w : Witness) (u : R) (x y z : ℝ) :
    (zonalR w u).val x y z = zonal w (u.val x y z) := by
  simp only [zonalR,zonal,sigma_val,R.val_mul,weight_val,leg_val,leg]

#print axioms root_val
#print axioms mult_val
#print axioms zonal_val
end T20.GapOrdinary
