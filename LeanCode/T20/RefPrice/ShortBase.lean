import T20.RefPrice.RowModel
namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open T20.Chamber.Price.Circuit TerminalChebyshev

def fixed (B : Bank) (i j : Label) : R :=
  (sigma 6 fun b => R.int (B.gram i 0 j j 0 b) * Tri.modeR 0 b.val).divide (2^92)

def shortBase (B : Bank) (i j : Label) (t : R) :=
  R.nat 2 * fixed B i j + sigma 6 fun k =>
    (R.nat 1 - t^2)^k.val * Tri.beta B i k j j 0 0

theorem fixed_at {B : Bank} {D : Matrices} (ok : B.Valid D) (h : Centered D)
    (i j : Label) (x : ℝ) : (fixed B i j).val x 0 0 =
    ∑ c ∈ range (D.cols i 0), ((Octa.sdig 64 (D.center i) c:ℝ) / 2^46)*D.beta i 0 j c x := by
  simp only [fixed,R.val_div _ _ (by decide : 0 < 2^92),sigma_val,R.val_mul,R.val_int,
    Tri.basis,Matrix.cons_val_zero,Nat.cast_pow,Nat.cast_ofNat,Bank.paired ok,h i j,
    Int.cast_sum,Int.cast_mul,sum_mul,sum_div,Matrices.beta,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  ring

theorem diagonal_at {B : Bank} {D : Matrices} (ok : B.Valid D)
    (i j : Label) (k : Fin 6) (x : ℝ) :
    (Tri.beta B i k j j 0 0).val x 0 0 =
    ∑ c ∈ range (D.cols i k), D.beta i k j c x ^ 2 := by
  simp_rw [sq]
  rw [←Bank.real_value ok]
  simp only [Tri.beta,R.val_div _ _ (by decide : 0 < 2^92),sigma_val,
    Nat.cast_pow,Nat.cast_ofNat,Bank.value,sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with h
  · simp [h]
  · rw [R.val_mul,R.val_mul,R.val_int,Tri.basis,Tri.basis]
    simp only [Matrix.cons_val_zero]
    ring

theorem short_at {B : Bank} {D : Matrices} (ok : B.Valid D) (h : Centered D)
    (i j : Label) (t : R) (x : ℝ) :
    (shortBase B i j t).val x 0 0 = (baseR D i j (R.onevar 0) t).val x 0 0 := by
  simp only [shortBase,baseR,R.val_add,R.val_mul,fixed_at ok h,sigma_val,
    diagonal_at ok,R.val_sum,R.val_pow,weight_val,amp_val,R.val_var,Matrix.cons_val_zero]

#print axioms short_at
end
end T20.ReferenceStage.Price
