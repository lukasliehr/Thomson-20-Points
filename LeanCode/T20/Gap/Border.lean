import T20.Gap.Silent
import T20.GapOrdinary.Code
noncomputable section
namespace T20.Gap.Marked
open T20.Crossing (R cheb_val)
open T20.GapOrdinary
open Finset

def argR (t : R) := R.divide (R.nat 1000*t+R.nat 111) 889

theorem arg_val (t : R) (x y z : ℝ) :
    (argR t).val x y z = Gap.arg (t.val x y z) := by
  simp only [argR,Gap.arg,R.val_div _ _ (show 0 < 889 by decide),R.val_add,R.val_mul,
    R.val_nat,Nat.cast_ofNat]

def sideR (w : Witness) (m : Mode) :=
  R.divide (R.nat ((Nat.sqrt (10^36 / (10^6-w.endpoint.natAbs^2)))^m.val)) ((10^15)^m.val)

theorem side_val (w : Witness) (m : Mode) (x y z : ℝ) :
    (sideR w m).val x y z = side w m := by
  have pd : 0 < ((10^15)^m.val : ℕ) := by positivity
  simp only [sideR,side,base,R.val_div _ _ pd,R.val_nat,Nat.cast_pow,Nat.cast_ofNat,div_pow]

/-- Each border test reads a single row and column. The sine column for mode
zero and the marker for any mode beyond the endpoint order are absent. -/
def seek (w : Witness) (b : Block) (m : Mode) (q : ℕ) (f : Fin b.par.n → R) :=
  if m.val < w.force.length+1 then
    if hi : w.force.length+1+q-m.val < b.par.n then
      sideR w m * f ⟨w.force.length+1+q-m.val,hi⟩ else R.nat 0
  else R.nat 0

theorem seek_val (w : Witness) (b : Block) (m : Mode) (q : ℕ) (f : Fin b.par.n → R)
    (x y z : ℝ) :
    (seek w b m q f).val x y z =
      ∑ i, marker w b m q i * (f i).val x y z := by
  unfold seek
  split_ifs with hm hi
  · let j : Fin b.par.n := ⟨w.force.length+1+q-m.val,hi⟩
    have he (i : Fin b.par.n) : i.val + m.val = w.force.length+1+q ↔ i = j := by
      rw [Fin.ext_iff]; dsimp only [j]; omega
    rw [R.val_mul,side_val]
    change side w m * (f j).val x y z = _
    simp [marker,hm,he]
  · have he (i : Fin b.par.n) : i.val + m.val ≠ w.force.length+1+q := by omega
    simp [marker,he]
  · simp [marker,hm]

def borderR (w : Witness) (m : Mode) (q : ℕ) (t : R) :=
  let b := block w m
  seek w b m q fun i => sumR fun j =>
    (matrixR b i j + matrixR b j i) * baseR b m (argR t) j

theorem basis_val (b : Block) (m : Mode) (t : R) (j : Fin b.par.n) (x y z : ℝ) :
    (baseR b m (argR t) j).val x y z = basis b m (t.val x y z) j := by
  unfold baseR basis
  split_ifs <;> simp [arg_val]

theorem border_val (w : Witness) (m : Mode) (q : ℕ) (t : R) (x y z : ℝ) :
    (borderR w m q t).val x y z =
      J (block w m) (basis (block w m) m (t.val x y z)) (marker w (block w m) m q) := by
  simp only [borderR,seek_val,sumR_val,R.val_mul,R.val_add,matrix_val,basis_val,border_sum]

#print axioms border_val
end T20.Gap.Marked
