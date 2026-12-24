import T20.Chamber.RootValues
namespace T20.Chamber.Price.Circuit
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Rank.Zonal
noncomputable section

theorem forward : ∀ p : PairId,
    (endpoints p).1 < (endpoints p).2 ∧ label (endpoints p).1 (endpoints p).2 = p := by
  decide +kernel

def predicted (W : Certificate) (Y : Config) (p : PairId) :=
  Marked.ev (W.argument Y p) (W.single p).data.K

theorem amount_sum (W : Certificate) (Y : Config) :
    W.amount Y = ∑ p, predicted W Y p := by
  unfold Certificate.amount
  rw [Octa.Accounting.pairSum]
  refine sum_congr rfl fun p _ => ?_
  change predicted W Y (label (endpoints p).1 (endpoints p).2) = _
  rw [(forward p).2]

theorem share_val (D : Matrices) (W : Certificate) (Y : Config) (p : PairId) :
    (sharing D p (endpoints p).1 (endpoints p).2 (R.onevar 0)).val (W.argument Y p) 0 0 =
      ∑ k,(D.factors W Y).sh (endpoints p).1 (endpoints p).2 k := by
  rw [sharing,sigma_val]
  refine sum_congr rfl fun k _ => ?_
  by_cases a : k=(endpoints p).1
  · simp [a,Factors.sh]
  by_cases b : k=(endpoints p).2
  · simp [b,Factors.sh]
  simp only [if_neg (not_or.mpr ⟨a,b⟩),sigma_val,R.val_mul,weight_val,evalCheb,
    R.val_var,Matrix.cons_val_zero,Factors.sh,if_pos (And.intro (forward p).1 (And.intro a b)),
    Matrices.factors,(forward p).2]

theorem zonal_val (D : Matrices) (W : Certificate) (Y : Config) (i j : Label)
    (U : R) (x : ℝ) (hU : U.val x 0 0=product Y i j) :
    (spherical D i j U).val x 0 0 =
      (D.factors W Y).zone Y i j + (D.factors W Y).zone Y j i := by
  simp only [spherical,R.val_mul,R.val_nat,Nat.cast_ofNat,sigma_val,weight_val,
    legR_val,hU,Factors.zone,Matrices.factors,
    show product Y j i=product Y i j from real_inner_comm ..]
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

#print axioms share_val
#print axioms zonal_val
end
end T20.Chamber.Price.Circuit
