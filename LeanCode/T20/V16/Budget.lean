import T20.V16.Resum
namespace T20.V16
open T20.Inner CaseGeometry Finset GeometryC12Weights
noncomputable section

theorem mass_eq (D : Data) (n : D.Z.length=24) :
    D.mass = ((D.Z.map fun u => u^2).sum:ℕ)/(2^49:ℝ)^2 := by
  rw [sum_mapD D.Z 0 (fun u => u^2),Nat.cast_sum,Finset.sum_div]
  simp only [Data.mass,Data.z,div_pow,Nat.cast_pow]
  rw [←n]

theorem charged : dataH.mass=diagonalCost := by
  rw [mass_eq dataH rfl]
  norm_num [dataH,diagonalCost]

theorem fee (j : ℕ) : dataH.loss j=380/10^9 := by
  unfold Data.loss
  split_ifs <;> rfl

theorem retained_total {Y : Config} {F : Faceted Y} (ha : admissible Y) (hs : stationary Y)
    (hd : Degrees Y F) (hc : Cap Y F) {cost : Triple} (checked : Data.LocalBounds dataH Y F cost) :
    triples cost + lowerComparison ≤ energy Y + linearEdge*54 + linearWedge*(wedgeCount F:ℝ) + offset := by
  have a := Data.aggregate (Y:=Y) (F:=F) (D:=dataH) ⟨preparedH,ha,hc⟩ checked hs
  have b := dataH.tax_nonneg Y F hd
  have eq : (fun i j k => dataH.bonus Y F i j k + shares (dataH.charge Y F) i j k) =
      (fun i j k => lift3 Y F dataH.affine i j k + 380/10^9) := by
    funext i j k
    simp only [Data.bonus,Data.credit,fee,Data.charge,shares,lift3,tag_swap Y F k j,tag_swap Y F j i,tag_swap Y F k i]
    ring
  have total := congrArg triples eq
  simp only [triples_add,triples_const,affine_total hd] at total
  rw [charged,show dataH.c=74493153237853 by rfl] at a
  unfold lowerComparison
  linarith only [a,b,total]

theorem comparison {Y : Config} {F : Faceted Y} (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (upper : ∀ i, (F.atlas.nbr i).card ≤ 7) (h : OrientedHull F.mask Y) (near : NonedgeBounds F.mask Y)
    {cost : Triple} (checked : Data.LocalBounds dataH Y F cost)
    (keep : retainedSlack F ≤ triples cost) : DegreeComparison F := by
  have r := retained_total ha hs (degrees F ha hs hu upper) (cap_of_domains F ha (h.strong near ha hs hu)) checked
  exact le_trans (add_le_add_left keep _) r
#print axioms comparison
end
end T20.V16
