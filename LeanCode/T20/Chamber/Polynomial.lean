import T20.Chamber.Columns
import T20.GapOrdinary.Code
namespace T20.Chamber.Price.Circuit
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val horner horner_val)
open Finset CaseGeometry TerminalChebyshev Rank.Zonal
noncomputable section

def frac (q : ℚ) := (R.int q.num).divide q.den
theorem frac_val (q : ℚ) (x y z : ℝ) : (frac q).val x y z = (q:ℝ) := by
  rw [frac,R.val_div _ _ q.den_pos,R.val_int,Rat.cast_def]

def evalQ (X : R) : List ℚ → R
  | [] => R.nat 0
  | a::l => frac a + X * evalQ X l

theorem evalQ_val (X : R) (q : List ℚ) (x y z : ℝ) :
    (evalQ X q).val x y z = Marked.ev (X.val x y z) q := by
  induction q with
  | nil => simp [evalQ,Marked.ev]
  | cons a l h => rw [evalQ,R.val_add,frac_val,R.val_mul,h,Marked.ev]

def cheb (X : R) := fun j => evalQ X (Octa.PairExpansion.cheb j)

theorem evalCheb (X : R) (n : Nat) (x y z : ℝ) :
    (cheb X n).val x y z = mode n (X.val x y z) := by
  rw [cheb,evalQ_val,Octa.PairExpansion.ev_cheb]

def legR (n : Fin 18) (u : R) :=
  let f := legendreBank ⟨n.val+1,by omega⟩
  (horner u f.num).divide f.denominator

theorem legPos : ∀ n : Fin 18, 0 < (legendreBank ⟨n.val+1,by omega⟩).denominator := by
  decide +kernel

theorem legR_val (n : Fin 18) (u : R) (x y z : ℝ) :
    (legR n u).val x y z = legendreValue (u.val x y z) (n.val+1) := by
  rw [legR,bank_value ⟨n.val+1,by omega⟩,R.val_div _ _ (legPos n),horner_val]
  rfl

def interval (r : Single) (x : R) :=
  frac ((r.data.lo+r.data.hi)/2) + frac ((r.data.hi-r.data.lo)/2) * x

theorem interval_val (r : Single) (t : ℝ) :
    (interval r (R.onevar 0)).val (r.arg t) 0 0 = t := by
  have pos := sub_pos.mpr ((Rat.cast_lt (K:=ℝ)).mpr r.ordered)
  simp only [interval,R.val_add,R.val_mul,frac_val,Rat.cast_div,Rat.cast_add,
    Rat.cast_sub,Rat.cast_ofNat,R.val_var,Matrix.cons_val_zero,Single.arg]
  field_simp
  ring

def weight (t : ℕ) (c : ℕ) := (R.int (Octa.sdig 64 t c)).divide (2^46)
theorem weight_val (t c : ℕ) (x y z : ℝ) :
    (weight t c).val x y z = (Octa.sdig 64 t c:ℝ)/2^46 := by
  rw [weight,R.val_div _ _ (by decide : 0<2^46),R.val_int,Nat.cast_pow,Nat.cast_ofNat]

def amp (D : Matrices) (i : Label) (k : Fin 6) (j : Label) (c : Nat) (x : R) :=
  sigma 6 fun a => weight (D.features i k j a) c * cheb x a.val

theorem amp_val (D : Matrices) (i : Label) (k : Fin 6) (j : Label) (c : Nat)
    (X : R) (x y z : ℝ) :
    (amp D i k j c X).val x y z = D.beta i k j c (X.val x y z) := by
  simp only [amp,sigma_val,R.val_mul,weight_val,evalCheb,Matrices.beta]

#print axioms amp_val
#print axioms interval_val
end
end T20.Chamber.Price.Circuit
