import T20.RefPrice.Accounting
namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Crossing (R)
open T20.Chamber.Price.Circuit

def adjustment (q : Task) (k : ℕ) (x : R) :=
  let row := (extras q)[k]!
  frac (scaleQ q) * (frac row.1 + frac row.2.1*x + frac row.2.2*x^2)
    - evalQ (R.nat 1000*x) (chargeQ q k)

theorem adjustment_at (q : Task) (k : ℕ) (x : R) (a b c : ℝ) :
    (adjustment q k x).val a b c = adjust q k (x.val a b c) := by
  simp only [adjustment,adjust,evalExtra,R.val_add,R.val_mul,R.val_sub,
    frac_val,evalQ_val,R.val_nat,R.val_pow,Nat.cast_ofNat]

def equation (D : Matrices) (W : Certificate) (q : Task) (p : PairId) :=
  let (i,j) := endpoints p
  let x := R.onevar 0
  let t := interval (W.single p) x
  evalQ x (W.single p).data.K + adjustment q (group p) t -
    (sharing D p i j x + baseR D i j x t + baseR D j i x t + spherical D i j t)

def exactPair (D : Matrices) (W : Certificate) (q : Task) (p : PairId) (degree width : ℕ) :=
  Separation.Poly.signedCheck (Tri.cube degree width) 0 0 (equation D W q p).num

theorem erase {D W q p degree width} (h : exactPair D W q p degree width = true) (x : ℝ) :
    (equation D W q p).val x 0 0 = 0 := by
  have zero := Separation.Poly.check_sound (Separation.Poly.signed_sound h) x 0 0
  rw [R.val,zero]
  simp

#print axioms adjustment_at
#print axioms erase
end
end T20.ReferenceStage.Price
