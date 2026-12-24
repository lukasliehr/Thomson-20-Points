import T20.OctaAccounting
namespace T20.Octa.Accounting
open EndpointRoot CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

theorem circle_zero_root (u : ℝ) (k : Nat) : TerminalRooted.circle 1 u u (k+1) = 0 := by
  cases k <;> simp [TerminalRooted.circle]
theorem circle_diagonal (u : ℝ) (k : Nat) :
    TerminalRooted.circle u u 1 k = (1-u^2)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [TerminalRooted.circle]
  | one => simp [TerminalRooted.circle,pow_two]
  | more k h₀ h₁ => rw [TerminalRooted.circle,h₀,h₁,pow_succ,pow_succ,pow_succ]; ring

private theorem selfData : ∀ i : Fin 20,
    0 < FactorData.roots[rootBlock i 0]!.size ∧ active i 0 i = {0} ∧ RootExpansion.deg i 0 0 = 0 := by decide +kernel

theorem gram00 (i : Fin 20) : RootExpansion.gramQ i 0 0 0 = biasQ i := by
  have raw := RootGram.exactGram (RootExpansion.blockId i 0) 0 0 (selfData i).1 (selfData i).1
  unfold RootExpansion.gramQ biasQ
  rw [raw,bias_checked]
  simp only [RootExpansion.blockId,pow_two]

theorem root_single {Y : Config} (hy : admissible Y) (i : Fin 20) : root Y (i,i,i) = (biasQ i:ℝ) := by
  have t : product Y i i = 1 := by simp [product,real_inner_self_eq_norm_sq,hy.2]
  simp only [root]
  rw [sum_eq_single 0]
  · simp only [t,Fin.val_zero,TerminalRooted.circle,mul_one]
    rw [EndpointRoot.physical_bilinear,EndpointRoot.bilinear,(selfData i).2.1]
    simp [gram00,(selfData i).2.2,TerminalChebyshev.mode]
  · intro k _ hk
    obtain ⟨n,nn⟩ := Nat.exists_eq_succ_of_ne_zero (show k.val ≠ 0 by exact fun h => hk (Fin.ext h))
    simp only [t,nn,circle_zero_root,mul_zero,sum_const_zero]
  · simp

private theorem legAtOne (k : Fin 12) : (zFormula k).val 1=1 := by
  apply Rank.Zonal.Formula.one
  fin_cases k
  · exact Rank.Zonal.leg1_ok
  · exact Rank.Zonal.leg2_ok
  · exact Rank.Zonal.leg3_ok
  · exact Rank.Zonal.leg4_ok
  · exact Rank.Zonal.leg5_ok
  · exact Rank.Zonal.leg6_ok
  · exact Rank.Zonal.leg7_ok
  · exact Rank.Zonal.leg8_ok
  · exact Rank.Zonal.leg9_ok
  · exact Rank.Zonal.leg10_ok
  · exact Rank.Zonal.leg11_ok
  · exact Rank.Zonal.leg12_ok

def zTerm (k : Fin 12) (i c : Fin 20) := sdig 64 (FactorData.zonalRows[k.val]!)[i.val]! c.val
def zoneSq : Fin 12 → Int := ![31423563923851213549928394, 7321604789516491486266262, 1350196144296407819050746, 313343579550213996190834, 106194386743088295663300, 28859565140263940777016, 24847254378837928004830, 19507342698333375238930, 16842518934092301831802, 15619280114350491878214, 15345752335090313383176, 16941936136059103903466]
private theorem zone0 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 0 i c)^2) = zoneSq 0 := by decide +kernel
private theorem zone1 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 1 i c)^2) = zoneSq 1 := by decide +kernel
private theorem zone2 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 2 i c)^2) = zoneSq 2 := by decide +kernel
private theorem zone3 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 3 i c)^2) = zoneSq 3 := by decide +kernel
private theorem zone4 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 4 i c)^2) = zoneSq 4 := by decide +kernel
private theorem zone5 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 5 i c)^2) = zoneSq 5 := by decide +kernel
private theorem zone6 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 6 i c)^2) = zoneSq 6 := by decide +kernel
private theorem zone7 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 7 i c)^2) = zoneSq 7 := by decide +kernel
private theorem zone8 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 8 i c)^2) = zoneSq 8 := by decide +kernel
private theorem zone9 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 9 i c)^2) = zoneSq 9 := by decide +kernel
private theorem zone10 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 10 i c)^2) = zoneSq 10 := by decide +kernel
private theorem zone11 : (∑ i : Fin 20,∑ c : Fin 20,(zTerm 11 i c)^2) = zoneSq 11 := by decide +kernel
private theorem zone (k : Fin 12) : (∑ i : Fin 20,∑ c : Fin 20,(zTerm k i c)^2) = zoneSq k := by
  fin_cases k
  · exact zone0
  · exact zone1
  · exact zone2
  · exact zone3
  · exact zone4
  · exact zone5
  · exact zone6
  · exact zone7
  · exact zone8
  · exact zone9
  · exact zone10
  · exact zone11
private theorem trace_numerator : ((∑ k : Fin 12,zoneSq k : ℤ):ℚ)/2^92 = 20326433236847221301058485/2475880078570760549798248448 := by decide +kernel

theorem zonal_trace {Y : Config} (hy : admissible Y) : (∑ i,Z Y i i) = (tr zonal:ℝ) := by
  have self (k : Fin 12) (i c : Fin 20) : zonalWeight k c i*zonalWeight k c i*(zFormula k).val (product Y i i) =
      (((zTerm k i c)^2:ℤ):ℝ)/2^92 := by
    rw [show product Y i i=1 by simp [product,real_inner_self_eq_norm_sq,hy.2],legAtOne]
    simp [zonalWeight,zTerm];ring
  simp only [Z,self]
  rw [sum_comm]
  simp only [← sum_div,← Int.cast_sum,zone]
  rw [trace_charges.2,←trace_numerator]
  push_cast
  ring

theorem diagonal_identity {Y : Config} (hy : admissible Y) :
    (∑ i,root Y (i,i,i)) + (∑ i,Z Y i i) = (traceCost:ℝ) := by
  simp only [root_single hy,zonal_trace hy]
  rw [← Rat.cast_sum,bias_matches_root_trace,trace_eq]
  push_cast
  ring

#print axioms diagonal_identity
end
end T20.Octa.Accounting
