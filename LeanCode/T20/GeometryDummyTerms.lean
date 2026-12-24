import T20.GeometryDummyDual
import T20.GeometryValAnalytic

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Dummy
open Valence

def Good (X : Family) := Function.Injective X ∧ ∀ i,‖X i‖=1
theorem good_extend {Y : Config} (ha : admissible Y) {n : V} (hn : ‖n‖=1) {h : ℝ} (hh : h<1)
    (cap : ∀i,⟪n,Y i⟫≤h) : Good (extend Y n) := by
  refine ⟨?_,unit_extend ha hn⟩
  have ne (i : Fin 20) : n≠Y i := fun eq => by
    have hv := cap i
    rw [←eq,real_inner_self_eq_norm_sq,hn,one_pow] at hv
    exact (not_lt_of_ge hv) hh
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact False.elim (ne _ e)
  · exact False.elim (ne _ e.symm)
  · exact congrArg Fin.succ (ha.1 e)

theorem lower {X : Family} (ha : Good X) (i j : I) : -1≤gram X i j := by
  have q := abs_real_inner_le_norm (X i) (X j)
  rw [ha.2,ha.2,one_mul] at q
  exact (abs_le.mp q).1

theorem mixed_abs {X : Family} (ha : Good X) (i j k : I) :
    |gram X j k-gram X i j*gram X i k|≤1 := by
  have h := Bern.sphere_det (ha.2 i) (ha.2 j) (ha.2 k)
  have diag (i j : I) : (gram X i j)^2≤1 := by
    simpa only [gram,ha.2,one_pow,mul_one] using Separation.inner_sq_le (X i) (X j)
  change 0≤Bern.det (gram X i j) (gram X i k) (gram X j k) at h
  have hb := mul_nonneg (sub_nonneg.mpr (diag i j)) (sq_nonneg (gram X i k))
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  unfold Bern.det at h
  nlinarith only [h,hb,sq_nonneg (gram X i j)]

theorem chord {X : Family} (ha : Good X) (i j : I) :
    Real.sqrt (2-2*gram X i j)=‖X i-X j‖ := by
  rw [←Real.sqrt_sq (norm_nonneg (X i-X j)),norm_sub_sq_real,ha.2,ha.2]
  exact congrArg Real.sqrt (by unfold gram;ring)
theorem gram_self {X : Family} (ha : Good X) (i : I) : gram X i i=1 := by simp [gram,ha.2]

theorem origin_force (X : Family) (s : Products) (i j : I) : mixedForce X s i j i=0 := by
  simp [mixedForce,T20.forceTerm]
theorem diagonal_force {X : Family} (ha : Good X) (s : Products) {i j : I} (hij : i≠j) :
    mixedForce X s i j j = if i=0 ∨ j=0 then 0 else s i j*(1+gram X i j)*‖X i-X j‖⁻¹/2 := by
  by_cases hp : i=0 ∨ j=0
  · rcases hp with h|h <;> simp [mixedForce,h]
  · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hij))
    have e : 1-gram X i j*gram X i j=(1+gram X i j)*‖X i-X j‖^2/2 := by
      rw [norm_sub_sq_real,ha.2,ha.2,gram]
      ring
    have w : ⟪X j,forceTerm (X i) (X j)⟫ = (‖X i-X j‖⁻¹)^3*(gram X j j-gram X i j*gram X i j) := by
      simp only [forceTerm,real_inner_smul_right,inner_sub_right,gram]
      rw [real_inner_comm (X i) (X j)]
    rw [mixedForce,if_neg (by tauto : ¬(i=0 ∨ j=0 ∨ i=j)),if_neg hp,w,gram_self ha,e]
    field_simp

namespace Certificate
variable (D : Certificate) (X : Family)
def domain := ∀ i j, i≠j → gram X i j ≤ if i=0 ∨ j=0 then D.h else 0.778
theorem domain_extend {Y : Config} {n : V} (hp : ∀j,⟪n,Y j⟫≤D.h)
    (hcap : ∀i j,i≠j → Separation.gram Y i j≤0.778) : D.domain (extend Y n) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · simpa [extend,gram] using hp _
  · simpa [extend,gram,real_inner_comm (Y _) n] using hp _
  · simpa [extend,gram,Separation.gram] using hcap _ _ (fun h=>hij (congrArg Fin.succ h))

theorem weight_bound (p : List ℤ) {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) D.h) (hh : 0.778≤D.h) :
    |Valence.scaled p (Valence.arg t)| ≤ D.extendedNorm p := by
  have hZ : Valence.arg t ∈ Set.Icc (-1:ℝ) (Valence.arg D.h) := by
    unfold Valence.arg; constructor <;> linarith [ht.1,ht.2]
  have hTop : 1≤Valence.arg D.h := by unfold Valence.arg; linarith
  simp only [Valence.scaled,Curves.seriesR,extendedNorm,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^48)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2^48)).mpr
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (GeometryChebOuter.extended k.val hTop hZ)
    (abs_nonneg (((p.getD k.val 0):ℤ):ℝ))
  linarith only [h]

def roots : Roots where
  count := D.orders
  rank := D.ranks
  amp i m r j := if i=j then 0 else D.data.amp (cls i) (cls j) m r (gram X i j)
def weights (i j : I) := -D.data.weight (cls i) (cls j) (gram X i j)
def corrected := (D.roots X).S X-mixedForce X (D.weights X)
def base (i j : I) := D.basic (cls i) (cls j) (gram X i j)
def distributed (i j k : I) := D.share (cls i) (cls j) (cls k) (gram X i j)
def zpair (i j : I) := D.zone (cls i) (cls j) (gram X i j)
def bound (i _j _k : I) := D.constant (cls i)

theorem S_eq {i j k : I} (h : i≠j) (g : i≠k) :
    (D.roots X).S X i j k = D.angular (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  simp only [roots,Roots.S,if_neg h,if_neg g,angular]
  rfl
theorem zero : rootConst (D.corrected X)=0 := by
  simp [rootConst,corrected,Roots.S,roots,mixedForce]

end Certificate
end T20.Dummy
