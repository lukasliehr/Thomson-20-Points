import T20.Gap.Border
noncomputable section
namespace T20.Gap.Marked
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open T20.GapOrdinary
open Finset

def diagR (w : Witness) (m : Mode) (q : ℕ) :=
  let b := block w m
  seek w b m q fun i => seek w b m q fun j => matrixR b i j

theorem diag_val (w : Witness) (m : Mode) (q : ℕ) (x y z : ℝ) :
    (diagR w m q).val x y z =
      pairing (block w m) (marker w (block w m) m q) (marker w (block w m) m q) := by
  simp only [diagR,seek_val,matrix_val,pairing,dotProduct,Matrix.mulVec]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (sum_congr rfl fun _ _ => mul_comm ..)

def first (x d : R) : ℕ → R × R
  | 0 => (x,R.nat 1)
  | k+1 => let r := first x d k
           (x*r.1-d*r.2,r.1+x*r.2)

theorem first_eq (e d : R) (x y z : ℝ) (k : ℕ) :
    ((first e d k).1.val x y z,(first e d k).2.val x y z) =
      wave (e.val x y z) (d.val x y z) (k+1) := by
  induction k with
  | zero => simp [first,wave]
  | succ k ih =>
    rw [first,wave,←ih]
    simp

def realPart (e d : R) : ℕ → R
  | 0 => R.nat 1
  | k+1 => (first e d k).1

theorem real_eq (e d : R) (x y z : ℝ) (k : ℕ) :
    (realPart e d k).val x y z = (wave (e.val x y z) (d.val x y z) k).1 := by
  cases k with
  | zero => simp [realPart,wave]
  | succ k => exact congrArg Prod.fst (first_eq e d x y z k)

def detR (t a c : R) := R.nat 1+R.nat 2*t*a*c-t^2-a^2-c^2

theorem det_val (t a c : R) (x y z : ℝ) :
    (detR t a c).val x y z = Bern.det (t.val x y z) (a.val x y z) (c.val x y z) := by
  simp [detR,Bern.det]

def reR (w : Witness) (m : Mode) (t a c : R) :=
  realPart (c-t*a) (detR t a c) m.val * borderR w m 0 a

theorem re_val {w : Witness} (hw : w ∈ witnesses) (m : Mode) (t a c : R) (x y z v : ℝ) :
    (reR w m t a c).val x y z = gain w m (t.val x y z) (a.val x y z) (c.val x y z) v := by
  rw [gain_re hw,reR,R.val_mul,real_eq,border_val,R.val_sub,R.val_mul,det_val]

def feeR (w : Witness) (m : Mode) (t : R) :=
  (R.nat 1-t^2)^m.val * (borderR w m 0 t - (diagR w m 0 + diagR w m 1))

theorem fee_val (w : Witness) (m : Mode) (t : R) (x y z : ℝ) :
    (feeR w m t).val x y z = fee w m (t.val x y z) := by
  simp only [feeR,fee,R.val_mul,R.val_pow,R.val_sub,R.val_add,R.val_nat,
    Nat.cast_one,border_val,diag_val]

#print axioms re_val
#print axioms fee_val
end T20.Gap.Marked
