import T20.Chamber.PairCode
namespace T20.Chamber.Price.Circuit
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry Matrices Factors
noncomputable section

variable (D : Matrices) (W : Certificate) {Y : Config} {i j : Label}

def linear (Y : Config) (i j : Label) :=
  ∑ c ∈ range (D.cols i 0), (Octa.sdig 64 (D.center i) c:ℝ)/2^46 *
    D.beta i 0 j c (Matrices.axis W Y i j)

theorem one_end (ne : i ≠ j) (Y : Config) :
    (D.factors W Y).root Y (i,i,j) = linear D W Y i j ∧
    (D.factors W Y).root Y (i,j,i) = linear D W Y i j := by
  constructor
  · simp only [root, factors, atRoot, if_pos rfl, if_neg ne,linear]
    rw [sum_eq_single (0 : Fin 6)]
    · simp [TerminalRooted.circle]
    · intro k _ hk
      simp [hk]
    · simp
  · simp only [root, factors, atRoot, if_pos rfl, if_neg ne,linear]
    rw [sum_eq_single (0 : Fin 6)]
    · simp [TerminalRooted.circle,mul_comm]
    · intro k _ hk
      simp [hk]
    · simp

theorem two_ends (hy : admissible Y) (ne : i ≠ j) :
    (D.factors W Y).root Y (i,j,j) =
      ∑ n : Fin 6, (1-(product Y i j)^2)^n.val *
        ∑ c ∈ range (D.cols i n), (D.beta i n j c (Matrices.axis W Y i j))^2 := by
  have diag : product Y j j=1 := by rw [product,real_inner_self_eq_norm_sq,hy.2];norm_num
  simp only [root, factors, atRoot, if_neg ne, diag, Octa.Accounting.circle_diagonal]
  exact sum_congr rfl fun k _ => by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem base_value (hy : admissible Y) (ne : i ≠ j) (X U : R) (x : ℝ)
    (hX : X.val x 0 0 = Matrices.axis W Y i j) (hU : U.val x 0 0 = product Y i j) :
    (baseR D i j X U).val x 0 0 =
    (D.factors W Y).root Y (i,i,j) + (D.factors W Y).root Y (i,j,i) +
      (D.factors W Y).root Y (i,j,j) := by
  rw [(one_end D W ne Y).1,(one_end D W ne Y).2,two_ends D W hy ne]
  simp only [baseR, R.val_add,R.val_mul,R.val_sub,R.val_pow,R.val_sum,R.val_nat,Nat.cast_one,
    Nat.cast_ofNat, sigma_val,amp_val,weight_val,hX,hU,linear]
  rw [two_mul]

#print axioms base_value
end
end T20.Chamber.Price.Circuit
