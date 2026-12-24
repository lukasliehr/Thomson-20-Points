import T20.Contact.Resum
namespace T20.Counts
open T20.Inner CaseGeometry.Contact Finset
noncomputable section

theorem mass_eq (D : Data) (n : D.Z.length=24) :
    D.mass = ((D.Z.map fun u => u^2).sum:ℕ)/(2^49:ℝ)^2 := by
  rw [sum_mapD D.Z 0 (fun u => u^2),Nat.cast_sum,Finset.sum_div]
  simp only [Data.mass,Data.z,div_pow,Nat.cast_pow]
  rw [←n]

theorem charged : dataH.mass=FaceCount.H425P.cost := by
  rw [mass_eq dataH rfl]
  norm_num [dataH,FaceCount.H425P.cost]

theorem fee (j : ℕ) : dataH.loss j=160/10^9 := by
  unfold Data.loss
  split_ifs <;> rfl

theorem contact_comparison {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hc : Cap Y) (hu : energy Y≤150.881568334)
    (common : CommonLimit Y) (checked : dataH.Checked) : CountComparison Y := by
  have a := Data.aggregate (Y:=Y) (D:=dataH) ⟨preparedH,ha,hc⟩ checked hs
  have b := dataH.tax_nonneg Y (degrees_of_energy ha hs hc hu) common
  have eq : (fun i j k => dataH.bonus Y i j k + shares (dataH.charge Y) i j k) =
      (fun i j k => affineH Y i j k + 160/10^9) := by
    funext i j k
    simp only [Data.bonus,Data.credit,fee,Data.charge,shares,affineH,tag_swap Y k j,tag_swap Y j i,tag_swap Y k i]
    ring
  have total := congrArg triples eq
  simp only [triples_add,triple_const,total_affine] at total
  rw [charged,show dataH.c=74511699026159 by rfl] at a
  unfold CountComparison FaceCount.H425P.budget
  linarith only [a,b,total]
#print axioms contact_comparison
end
end T20.Counts
