import T20.NumericCovariance
import T20.NumericChord
import T20.LocalRotation

namespace T20.Numeric
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

def referenceConfig : Config := fun i => vec (referencePoint i.val)
def rawMoment (i j : Fin 3) := (moment referencePoint i j).real

private theorem coordinate (u : V3) (k : Fin 3) :
    (if k=0 then u.1 else if k=1 then u.2.1 else u.2.2).real = vec u k := by
  fin_cases k <;> rfl
private theorem rawMoment_eq (i j : Fin 3) : rawMoment i j = ∑ a, referenceConfig a i * referenceConfig a j := by
  unfold rawMoment moment
  rw [foldReal]
  change (↑(0:ℕ):ℝ) + _ = _
  rw [Nat.cast_zero,zero_add]
  calc
    _ = ∑ k ∈ range 20, vec (referencePoint k) i * vec (referencePoint k) j := by
      apply sum_congr rfl
      intro k _
      exact congrArg₂ (fun x y : ℝ => x*y) (coordinate (referencePoint k) i) (coordinate (referencePoint k) j)
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k => vec (referencePoint k) i * vec (referencePoint k) j) 20).symm

private theorem off_ref (i j : Fin 3) (hn : i≠j) : |rawMoment i j| ≤ (offCap true i j : ℝ)/10000 := by
  have bit := covChecks true i j
  simp only [covCheck,if_pos rfl,if_neg hn,Bool.and_eq_true_iff] at bit
  apply abs_le.mpr
  obtain ⟨l,h⟩ := bit
  have lo := Value.lt_of_test _ _ l
  have hi := Value.lt_of_test _ _ h
  constructor
  · convert lo.le using 1 <;> simp [Value.sub,Value.nat,Value.rat,rawMoment]
  · convert hi.le using 1 <;> simp [Value.rat,rawMoment]

private theorem rawPD : Matrix.PosDef (fun i j : Fin 3 => rawMoment i j - if i=j then (6.64:ℝ) else 0) := by
  apply covariancePD true (fun i j => rawMoment i j)
  · intro i j; simp only [rawMoment_eq]; exact sum_congr rfl fun a _ => mul_comm _ _
  · intro i
    have bit := covChecks true i i
    simp only [covCheck,if_pos rfl,↓reduceIte] at bit
    convert Value.lt_of_test _ _ bit using 1 <;> simp [Value.rat,rawMoment]
  · exact off_ref

theorem frameReference : Local.Frame referenceConfig := by
  intro z
  have h := rawPD.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, mul_sum, sub_mul, mul_sub,
    Finset.sum_sub_distrib,ite_mul,ite_self] at h
  have expanded : (∑ a, ⟪referenceConfig a,z⟫^2) =
      ∑ k, ∑ l, z k*(rawMoment k l)*z l := by
    calc
      _ = ∑ a : Fin 20, ∑ k : Fin 3, ∑ l : Fin 3, z k*(referenceConfig a k*referenceConfig a l)*z l := by
        apply sum_congr rfl
        intro a _
        rw [PiLp.inner_apply,sq,sum_mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by simp [Real.inner_apply]; ring
      _ = ∑ k : Fin 3, ∑ a : Fin 20, ∑ l : Fin 3, z k*(referenceConfig a k*referenceConfig a l)*z l := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro k _
        rw [sum_comm]
        simp only [rawMoment_eq,mul_sum,sum_mul]
  rw [expanded,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [Fin.sum_univ_three] at h ⊢
  have h01 : (0:Fin 3) ≠ 1 := by decide
  have h02 : (0:Fin 3) ≠ 2 := by decide
  have h12 : (1:Fin 3) ≠ 2 := by decide
  norm_num [Matrix.mulVec,dotProduct,h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12] at h ⊢
  nlinarith only [h]
#print axioms frameReference
end
end T20.Numeric
