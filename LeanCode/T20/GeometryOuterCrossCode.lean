import T20.GeometryOuterCrossModel

/-! Build rational polynomial circuits for the marked triple inequalities.
Coordinates with a given pair tag carry both the original and the normalized product. -/
open Finset T20.Inner
open CAP.ThreePoint (evR QZ evR_X0 evR_X1 evR_X2)
noncomputable section
namespace T20.Crossing.Code
open T20.Separation T20.GeometryDiagonal
open Edge Kind Site

def sigma (n : ℕ) [NeZero n] (f : Fin n → R) := R.sum (fun i => f (Fin.ofNat n i)) n
@[simp] theorem sigma_val (n : ℕ) [NeZero n] (f : Fin n → R) (x y z : ℝ) :
    (sigma n f).val x y z = ∑ i, (f i).val x y z := by
  simp [sigma, ← Fin.sum_univ_eq_sum_range, Fin.ofNat,Nat.mod_eq_of_lt]

structure EdgePoint where
  u : R
  v : R

def valid (p : Edge) (a : EdgePoint) (x y z : ℝ) := a.v.val x y z = normal p (a.u.val x y z)
def point (p : Edge) (x : R) : EdgePoint :=
  ⟨R.divide (R.int (lo p) + R.nat (width p)*x) 1000, R.nat 2*x-R.nat 1⟩

theorem point_u (p : Edge) (a : R) (x y z : ℝ) :
    (point p a).u.val x y z = T20.Bern.arg (span p) (a.val x y z) := by
  simp only [point,R.val_div _ _ (by decide : 0 < 1000), R.val_add, R.val_mul, R.val_int,
    R.val_nat, width_cast, Nat.cast_ofNat, T20.Bern.arg]
  rfl

theorem point_ok (p : Edge) (a : R) (x y z : ℝ) : valid p (point p a) x y z := by
  have hw : (T20.Bern.width (span p) : ℝ) ≠ 0 :=
    (show (0:ℝ) < T20.Bern.width (span p) by exact_mod_cast width_pos p).ne'
  simp only [valid,point_u,normal,posIn,Bern.Span.coord,Bern.arg]
  simp only [point,R.val_sub,R.val_mul,R.val_nat,Nat.cast_one,Nat.cast_ofNat]
  rw [show ∀ z : ℝ, 1000 * (z/1000) = z from fun _ => by ring,
    add_sub_cancel_left, mul_div_cancel_left₀ _ hw]

def circ (u v t : R) : ℕ → R
  | 0 => R.nat 1
  | 1 => t-u*v
  | n+2 => R.nat 2*(t-u*v)*circ u v t (n+1) - (R.nat 1-u*u)*(R.nat 1-v*v)*circ u v t n

@[simp] theorem circ_val (u v t : R) (x y z : ℝ) :
    ∀ m, (circ u v t m).val x y z = Q m (u.val x y z) (v.val x y z) (t.val x y z)
  | 0 => by simp [circ,Q,Separation.tangentPower,TerminalRooted.circle]
  | 1 => by simp [circ,Q,Separation.tangentPower,TerminalRooted.circle]
  | m+2 => by
    rw [circ]
    simp only [R.val_sub, R.val_mul, R.val_nat, Nat.cast_ofNat, Nat.cast_one, circ_val u v t x y z (m+1),
      circ_val u v t x y z m]
    rw [Rank.Fraction.Qstep]

def horner (u : R) : List ℤ → R
  | [] => R.nat 0
  | a::l => R.int a + u*horner u l

@[simp] theorem horner_val (u : R) (l : List ℤ) (x y z : ℝ) :
    (horner u l).val x y z = Rank.Zonal.eval (u.val x y z) l := by
  induction l with
  | nil => simp [horner, Rank.Zonal.eval]
  | cons a l ih => simp [horner, Rank.Zonal.eval, ih]

def Leg (n : Fin 14) (u : R) := R.divide (horner u (leg n).num) (leg n).denominator

@[simp] theorem leg_val (n : Fin 14) (u : R) (x y z : ℝ) :
    (Leg n u).val x y z = (leg n).val (u.val x y z) := by
  have hp : 0 < (leg n).denominator := by
    exact Rank.Zonal.leg_denom (Fin.ofNat 18 n.val)
  rw [Leg,R.val_div _ _ hp,horner_val,Rank.Zonal.Formula.val]

def Z (a b : Site) (u : R) : R :=
  sigma 14 fun n =>
    (sigma 2 fun j => scl ((zone a n).getD j 0) * scl ((zone b n).getD j 0)) * Leg n u

theorem zval (a b : Site) (u : R) (x y z : ℝ) :
    (Z a b u).val x y z = zonal a b (u.val x y z) := by
  simp only [Z,zonal,zcoeff,zentry,sigma_val,R.val_mul,leg_val,scl_val]

def Co (a : Site) (m d r : ℕ) := scl (((root a m).getD d []).getD r 0)

theorem co_val (a : Site) (m d r : ℕ) (x y z : ℝ) :
    (Co a m d r).val x y z = coeff a m d r := scl_val _ _ _ _

def Amp (a : Site) (p : Edge) (m r : ℕ) (u : EdgePoint) :=
  (R.sum (fun i => Co a m i r * cheb u.u i) (11-m)) +
    if m ≤ 5 ∧ marker a p ≠ 0 then
      Co a m (11-m+marker a p-1) r * (if m = 0 then u.v else R.nat 1)
    else R.nat 0

theorem amp_val (a : Site) {p : Edge} (m r : ℕ) {u : EdgePoint} {x y z : ℝ}
    (h : valid p u x y z) :
    (Amp a p m r u).val x y z = amp a p m r (u.u.val x y z) := by
  unfold valid at h
  simp only [Amp,amp, R.val_add, R.val_sum, R.val_mul, cheb_val, co_val]
  split_ifs <;> simp only [R.val_mul,R.val_nat,Nat.cast_one,Nat.cast_zero,h,co_val]

def Kernel (a : Site) (p q : Edge) (u v : EdgePoint) (t : R) :=
  sigma 11 fun m => sigma 13 fun r =>
    Amp a p m r u * Amp a q m r v * circ u.u v.u t m

theorem kernel_val (a : Site) {p q : Edge} {u v : EdgePoint} (t : R) {x y z : ℝ}
    (hu : valid p u x y z) (hv : valid q v x y z) :
    (Kernel a p q u v t).val x y z = kernel a p q (u.u.val x y z) (v.u.val x y z) (t.val x y z) := by
  simp only [Kernel,kernel,sigma_val,R.val_mul,amp_val _ _ _ hu,amp_val _ _ _ hv,circ_val]

end T20.Crossing.Code

