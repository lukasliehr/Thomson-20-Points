import T20.ReferenceComparison
import T20.Chamber.TriProof

namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

inductive Task where
  | mark (r : Fin 11)
  | coarse
  | fine

def domain : Task → Array (ℚ × ℚ)
  | .mark r => boxes (stage r)
  | .coarse => a45Bounds
  | .fine => r8cBounds

def fee : Task → ℚ
  | .mark r => (witness r).base
  | .coarse => 150881533082532498892 / 10^18
  | .fine => 150881568327600213190 / 10^18

def scaleQ : Task → ℚ
  | .mark r => if 9 ≤ r.val then 1/4 else 1
  | _ => 1

def extras : Task → Array (ℚ × ℚ × ℚ)
  | .coarse => a45Extra
  | _ => r8cExtra

def correction (t : Task) (Y : Config) := (scaleQ t : ℝ) * pairCorrection (extras t) Y

def bonus : Task → Config → ℝ
  | .mark r,Y => ∑ e ∈ orbitPairs (orbitId r),ev (1000*product Y e.1 e.2) (witness r).price
  | _,_ => 0

def chargeQ : Task → ℕ → List ℚ
  | .mark r,k => if orbitId r=k then (witness r).price else []
  | _,_ => []

def adjust (t : Task) (k : ℕ) (x : ℝ) :=
  (scaleQ t:ℝ)*evalExtra (extras t) k x - ev (1000*x) (chargeQ t k)

def group (p : PairId) := orbit (endpoints p).1 (endpoints p).2

theorem charge_total (t : Task) (Y : Config) :
    (∑ i : Label,∑ j : Label,if i<j then
      ev (1000*product Y i j) (chargeQ t (orbit i j)) else 0) = bonus t Y := by
  cases t with
  | coarse => simp [bonus,chargeQ,ev]
  | fine => simp [bonus,chargeQ,ev]
  | mark r =>
    rw [bonus,orbitPairs,sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [chargeQ]
    by_cases a : i<j
    · by_cases b : orbitId r=orbit i j
      · simp [a,b]
      · simp [a,b,Ne.symm b,ev]
    · simp [a]

theorem adjust_sum (t : Task) (Y : Config) :
    ∑ p, adjust t (group p) (raw Y p) = correction t Y - bonus t Y := by
  rw [←charge_total,correction,pairCorrection,Fintype.sum_prod_type,mul_sum,←sum_sub_distrib]
  simp_rw [mul_sum,←sum_sub_distrib]
  have eq (i j : Label) :
      (scaleQ t:ℝ) * (if i < j then evalExtra (extras t) (orbit i j) (inner ℝ (Y i) (Y j)) else 0) -
      (if i < j then ev (1000*product Y i j) (chargeQ t (orbit i j)) else 0) =
      if i < j then adjust t (orbit i j) (product Y i j) else 0 := by
    split_ifs <;> simp [adjust,product]
  simp_rw [eq]
  rw [Octa.Accounting.pairSum]
  rfl

theorem bonus_adjusted (r : Fin 11) (Y : Config) : correction (.mark r) Y ≤ 0 := by
  simp only [correction,extras,r8c_correction]
  have pos : (0:ℝ) ≤ (scaleQ (.mark r) : ℝ) := by
    rw [scaleQ]
    split_ifs <;> norm_num
  exact mul_nonpos_of_nonneg_of_nonpos pos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

#print axioms adjust_sum
#print axioms bonus_adjusted
end
end T20.ReferenceStage.Price
