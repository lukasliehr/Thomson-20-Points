import T20.Gap.Band
import T20.SepGap425Complete
namespace T20.Gap
open T20.Inner T20.Separation
noncomputable section

theorem common_any {r s : Witness} {l u θ : ℝ} (hr : r ∈ witnesses) (hs : s ∈ witnesses)
    (fr : Ordinary r) (fs : Ordinary s) (good : Band r s l u θ)
    (lh : -1<l) (uh : u<1) (ne : l<u) {Y : Config} (ha : admissible Y)
    (stat : stationary Y) (hu : energy Y ≤ ceiling) {i j : I} (ij : i ≠ j)
    (ht : gram Y i j ∈ Set.Icc l u) : Common Y i j θ := by
  rcases lt_or_gt_of_ne ij with fwd|rev
  · exact common_of_band hr hs fr fs good lh uh ne ha stat hu fwd ht
  · rw [gram_symm] at ht
    obtain ⟨k,hk,a,b⟩ := common_of_band hr hs fr fs good lh uh ne ha stat hu rev ht
    exact ⟨k,others_swap j i ▸ hk,b,a⟩

theorem length_eq : witnesses.length = 8 := by
  rw [← List.length_map (f:=Witness.endpoint),inventory.1]
  rfl

def row (k : Fin 8) : Witness := witnesses[k.val]'(length_eq.symm ▸ k.isLt)

theorem row_mem (k : Fin 8) : row k ∈ witnesses := List.getElem_mem ..

/-- Use distinct endpoint witnesses for the two bands meeting at 0.025. -/
structure RangeChecks : Prop where
  ordinary : ∀ k, Ordinary (row k)
  light₀ : Band (row 0) (row 1) 0.025 0.050 0.425
  light₁ : Band (row 1) (row 2) 0.050 0.075 0.425
  light₂ : Band (row 2) (row 3) 0.075 0.100 0.425
  heavy₀ : Band (row 4) (row 5) (-0.040) (-0.020) 0.435
  heavy₁ : Band (row 5) (row 6) (-0.020) 0.005 0.435
  heavy₂ : Band (row 6) (row 7) 0.005 0.025 0.435

namespace RangeChecks
variable (checks : RangeChecks)
variable {Y : Config} (ha : admissible Y) (stat : stationary Y)
    (hu : energy Y ≤ ceiling) {i j : I} (ij : i ≠ j)
include checks ha stat hu ij

theorem light (ht : gram Y i j ∈ Set.Icc (0.025:ℝ) 0.56) : Common Y i j 0.425 := by
  by_cases h₀ : gram Y i j ≤ 0.050
  · exact common_any (row_mem 0) (row_mem 1) (checks.ordinary 0) (checks.ordinary 1)
      checks.light₀ (by norm_num) (by norm_num) (by norm_num) ha stat hu ij ⟨ht.1,h₀⟩
  by_cases h₁ : gram Y i j ≤ 0.075
  · exact common_any (row_mem 1) (row_mem 2) (checks.ordinary 1) (checks.ordinary 2)
      checks.light₁ (by norm_num) (by norm_num) (by norm_num) ha stat hu ij ⟨le_of_not_ge h₀,h₁⟩
  by_cases h₂ : gram Y i j ≤ 0.100
  · exact common_any (row_mem 2) (row_mem 3) (checks.ordinary 2) (checks.ordinary 3)
      checks.light₂ (by norm_num) (by norm_num) (by norm_num) ha stat hu ij ⟨le_of_not_ge h₁,h₂⟩
  obtain ⟨k,hk,a,b⟩ := common425 ha stat hu ij ⟨by linarith only [h₂],by linarith only [ht.2]⟩
  exact ⟨k,hk,by linarith only [a],by linarith only [b]⟩

theorem heavy (ht : gram Y i j ∈ Set.Icc (-0.040:ℝ) 0.025) : Common Y i j 0.435 := by
  by_cases h₀ : gram Y i j ≤ -0.020
  · exact common_any (row_mem 4) (row_mem 5) (checks.ordinary 4) (checks.ordinary 5)
      checks.heavy₀ (by norm_num) (by norm_num) (by norm_num) ha stat hu ij ⟨ht.1,h₀⟩
  by_cases h₁ : gram Y i j ≤ 0.005
  · exact common_any (row_mem 5) (row_mem 6) (checks.ordinary 5) (checks.ordinary 6)
      checks.heavy₁ (by norm_num) (by norm_num) (by norm_num) ha stat hu ij ⟨le_of_not_ge h₀,h₁⟩
  exact common_any (row_mem 6) (row_mem 7) (checks.ordinary 6) (checks.ordinary 7)
    checks.heavy₂ (by norm_num) (by norm_num) (by norm_num) ha stat hu ij ⟨le_of_not_ge h₁,ht.2⟩

#print axioms light
#print axioms heavy
end RangeChecks

#print axioms common_any
#print axioms row_mem
end
end T20.Gap
