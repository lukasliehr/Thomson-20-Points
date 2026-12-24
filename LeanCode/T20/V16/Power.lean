import T20.GeometryC12Radials
import T20.GeometryC12EdgeWeight
namespace T20.V16
open Real GeometryC12Weights GeometryC12Radials
noncomputable section

def normArg (x : ℝ) := (2*x-0.2736-0.778)/(0.778-0.2736)
def approxPower (m : ℕ) (f : ℝ → ℝ) (t x y : ℝ) :=
  (1+t-x-y)^m*f (normArg x)*f (normArg y)
def lossPower (m : ℕ) (e : ℝ) :=
  let d := e*(5/4)^m
  d*(2+d)

private theorem ratio {x e f : ℝ} {m : ℕ} (hx : x∈Set.Icc (0.2736:ℝ) 0.778)
    (h : |1/(√(2-2*x))^m-f|≤e) : |1-(√(2-2*x))^m*f|≤e*(5/4)^m := by
  have r := chord_mem hx
  have a : 0<√(2-2*x) := by linarith only [r.1]
  have b : √(2-2*x)≤5/4 := by linarith only [r.2]
  have hp := pow_pos a m
  have eq : 1-(√(2-2*x))^m*f=(1/(√(2-2*x))^m-f)*(√(2-2*x))^m := by
    rw [sub_mul,div_mul_cancel₀ _ hp.ne',mul_comm f]
  rw [eq,abs_mul,abs_of_pos hp]
  exact mul_le_mul h (pow_le_pow_left₀ a.le b _) hp.le ((abs_nonneg _).trans h)

theorem product_error {u v d : ℝ} (hu : |1-u|≤d) (hv : |1-v|≤d) :
    |1-u*v|≤d*(2+d) := by
  have z := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [←abs_mul] at z
  rw [abs_le] at hu hv z ⊢
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,z.1,z.2]

theorem power_error {t x y e : ℝ} (m : ℕ) (f : ℝ → ℝ)
    (hx : x∈Set.Icc (0.2736:ℝ) 0.778) (hy : y∈Set.Icc (0.2736:ℝ) 0.778)
    (hc : |chi t x y|≤1)
    (a : |1/(√(2-2*x))^m-f (normArg x)|≤e)
    (b : |1/(√(2-2*y))^m-f (normArg y)|≤e) :
    |chi t x y ^ m-approxPower m f t x y| ≤ lossPower m e := by
  have px : 0<√(2-2*x) := by linarith only [(chord_mem hx).1]
  have py : 0<√(2-2*y) := by linarith only [(chord_mem hy).1]
  have h := product_error (ratio hx a) (ratio hy b)
  have p : |chi t x y ^ m|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc
  have eq : chi t x y ^ m-approxPower m f t x y =
      chi t x y ^ m * (1-((√(2-2*x))^m*f (normArg x))*((√(2-2*y))^m*f (normArg y))) := by
    unfold approxPower chi
    rw [mul_sub,mul_one,div_pow]
    rw [mul_mul_mul_comm ((√(2-2*x))^m) (f (normArg x)) ((√(2-2*y))^m) (f (normArg y)),
        ←mul_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero m (mul_pos px py).ne')]
    ring
  rw [eq,abs_mul]
  exact (mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans (by rw [one_mul];exact h)

def charge (t x y : ℝ) :=
  let z := (0.778-t)/(0.778-0.2736)
  let e : ℝ := 56295/562949953421312
  let e7 : ℝ := 25543/140737488355328
  let a := approxPower 1 approx1 t x y + lossPower 1 e
  let b := approxPower 3 approx3 t x y - lossPower 3 e
  let c := approxPower 5 approx5 t x y + lossPower 5 e
  let d := approxPower 7 approx7 t x y - lossPower 7 e7
  bank0 z*a+(bank1 z+bank2 z*(1-z))*(a-b+(3/5)*c-(1/7)*d)
#print axioms power_error
end
end T20.V16
