import T20.GeometryOuterCrossRat
import T20.GeometryOuterCrossTables
import T20.GeometryOuterCrossLayout
import CAP.Wsos.Cheb
import T20.SepInitial

/-! Real and rational-circuit versions of the radial approximants. -/
open Finset CAP.Wsos
noncomputable section
namespace T20.Crossing
open T20.Separation T20.GeometryDiagonal
open Edge Kind Site

def scaled (k : ℤ) : ℝ := (k : ℝ) / scale
def scl (k : ℤ) : R := R.divide (R.int k) scale

theorem scl_val (k : ℤ) (x y z : ℝ) : (scl k).val x y z = scaled k := by
  rw [scl,R.val_div _ _ (by decide : 0 < scale), R.val_int, scaled]

def width (p : Edge) := (hi p - lo p).toNat
def posIn (p : Edge) (t : ℝ) := (span p).coord t
def normal (p : Edge) (t : ℝ) := 2 * posIn p t - 1
def inBox (p : Edge) (t : ℝ) := (span p).contains t

theorem width_pos (p : Edge) : 0 < T20.Bern.width (span p) := by
  cases p <;> decide +kernel

theorem width_positive (p : Edge) : 0 < width p := by
  cases p <;> decide +kernel

theorem width_cast (p : Edge) : (width p:ℝ) = (T20.Bern.width (span p):ℝ) := by
  exact_mod_cast (show ((width p:ℕ):ℤ) = T20.Bern.width (span p)
    from Int.toNat_of_nonneg (width_pos p).le)

theorem normal_bound {p : Edge} {t : ℝ} (h : inBox p t) : |normal p t| ≤ 1 := by
  have ha := (T20.Bern.Span.param (width_pos p) h).1
  exact abs_le.mpr ⟨by unfold normal posIn; linarith [ha.1],
    by unfold normal posIn; linarith [ha.2]⟩

def normCode (p : Edge) (u : R) :=
  R.nat 2 * R.divide (R.nat 1000 * u - R.int (lo p)) (width p) - R.nat 1

theorem norm_val (p : Edge) (u : R) (x y z : ℝ) :
    (normCode p u).val x y z = normal p (u.val x y z) := by
  simp only [normCode,R.val_div _ _ (width_positive p), R.val_mul, R.val_nat, R.val_sub,
    R.val_int, Nat.cast_ofNat, Nat.cast_one, width_cast, normal, posIn, T20.Bern.Span.coord]
  rfl

def cheb (a : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => a
  | j+2 => R.nat 2*a*cheb a (j+1) - cheb a j

@[simp] theorem cheb_val (a : R) (x y z : ℝ) : ∀ n, (cheb a n).val x y z = tV (a.val x y z) n
  | 0 => by simp [cheb,tV]
  | 1 => by simp [cheb,tV]
  | j+2 => by rw [cheb,R.val_sub,R.val_mul,R.val_mul,R.val_nat, Nat.cast_ofNat,
      cheb_val a x y z (j+1), cheb_val a x y z j,tV]

def evalCheb (c : List ℤ) (u : ℝ) :=
  ∑ j ∈ range c.length, scaled (c.getD j 0) * tV u j
def encodeCheb (c : List ℤ) (u : R) :=
  R.sum (fun j => scl (c.getD j 0) * cheb u j) c.length

@[simp] theorem encode_val (c : List ℤ) (u : R) (x y z : ℝ) :
    (encodeCheb c u).val x y z = evalCheb c (u.val x y z) := by
  simp only [encodeCheb,R.val_sum,R.val_mul,scl_val,cheb_val,evalCheb]

def stBound (p : Edge) (a : Site) :=
  ∑ j ∈ range (st p a).length, |scaled ((st p a).getD j 0)|

def mult (p : Edge) (a : Site) (u : ℝ) := evalCheb (st p a) (normal p u)
def approx (p : Edge) (u : ℝ) := evalCheb (coefQ p) (normal p u)
def minor (p : Edge) (u : ℝ) := evalCheb (coefH p) (normal p u) - scaled (ep p)

theorem abs_mult {p : Edge} {u : ℝ} (h : inBox p u) (a : Site) :
    |mult p a u| ≤ stBound p a := by
  exact (Finset.abs_sum_le_sum_abs
    (fun j => scaled ((st p a).getD j 0) * tV (normal p u) j)
    (range (st p a).length)).trans
    (sum_le_sum fun j _ => (abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (CAP.Wsos.abs_tV_le (normal_bound h) j)))

def charge (p : Edge) (u : ℝ) :=
  1 + (1+u)/2 * (mult p (ends p).1 u + mult p (ends p).2 u)

def radial (p : Edge) (k : ℕ) (x : ℝ) : ℝ :=
  let u := 1-x^2/2
  match k with
  | 0 => charge p u - x*minor p u
  | 1 => 1 - x^3*(approx p u - scaled (er p))
  | _ => x^3*(approx p u + scaled (er p)) - 1

def radialCode (p : Edge) (k : ℕ) : R :=
  let x := R.onevar 0
  let u := R.nat 1 - R.divide (x^2) 2
  let z := normCode p u
  match k with
  | 0 => R.nat 1 + R.divide (R.nat 1 + u) 2 *
      (encodeCheb (st p (ends p).1) z + encodeCheb (st p (ends p).2) z) -
      x*(encodeCheb (coefH p) z - scl (ep p))
  | 1 => R.nat 1 - x^3*(encodeCheb (coefQ p) z - scl (er p))
  | _ => x^3*(encodeCheb (coefQ p) z + scl (er p)) - R.nat 1

theorem radialVal (p : Edge) (k : ℕ) (x : ℝ) :
    (radialCode p k).val x 0 0 = radial p k x := by
  rcases k with _|(_|k) <;> simp [radialCode, radial, R.val_div _ _ (by decide : 0 < 2),
    norm_val, charge, mult, approx, minor, scl_val]

def Table.arithmetic (t : Table) (p : Edge) (k : ℕ) : Bool :=
  Nat.blt 0 t.denom && CAP.UniPos.checkPoly t.params t.poly t.start t.cuts &&
    ((radialCode p k) - R.divide (R.polynomial t.params t.poly) t.denom).zeroTest

theorem Table.sound {t : Table} {p : Edge} {k : ℕ} (h : t.arithmetic p k = true)
    {x : ℝ}
    (hx : ((t.start:ℝ) - t.params.off) / 2^t.params.s ≤ x)
    (hx' : x ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ) - t.params.off) / 2^t.params.s) :
    0 ≤ radial p k x := by
  simp only [arithmetic, Bool.and_eq_true, Nat.blt_eq] at h
  exact
    have e := R.zero_sound h.2 x 0 0
    have he : radial p k x = CAP.UniPos.pEvalG t.params t.poly x / t.denom := by
      simpa only [R.val_sub, radialVal, R.val_div _ _ h.1.1, R.polynomial_val, sub_eq_zero] using e
    (div_nonneg (CAP.UniPos.checkPoly_sound _ _ _ _ h.1.2 x hx hx').1
      (Nat.cast_nonneg _)).trans_eq he.symm

end T20.Crossing

