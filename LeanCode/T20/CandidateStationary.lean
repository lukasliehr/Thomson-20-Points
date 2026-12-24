import T20.CandidateField
import T20.CandidateSmooth
namespace T20
noncomputable section
open Finset Filter
open scoped Topology RealInnerProductSpace

private theorem candidate_force_action (p : Fin 3 → ℝ) (k : SymKey) (i : Fin 20) :
    symMap k (rowForce (conf p) i) = rowForce (conf p) (Action.perm k i) := by
  let R := symMap k
  let σ := Action.perm k
  let e := Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr (Action.perm_onto k),Action.perm_onto k⟩
  have act (j) : R (conf p j) = conf p (σ j) := Action.rows p k j
  have trans (x y : V) : R (forceTerm x y) = forceTerm (R x) (R y) := by
    rw [forceTerm,forceTerm,map_smul,map_sub,map_smul,← R.map_sub x y,R.norm_map,R.inner_map_map]
  calc
    _ = ∑ j, R (forceTerm (conf p i) (conf p j)) := map_sum _ _ _
    _ = ∑ j, forceTerm (conf p (σ i)) (conf p (e j)) := sum_congr rfl (fun j _ => by rw [trans,act,act] <;> rfl)
    _ = _ := e.sum_comp (fun j => forceTerm (conf p (σ i)) (conf p j))

theorem stationary_of_restricted_critical (p : Fin 3 → ℝ) (hc : critical p) : stationary (conf p) := by
  classical
  have hb : CandidateBox p := ⟨hc.1,hc.2.1,hc.2.2.1⟩
  have had : admissible (conf p) := conf_admissible p hb
  let A := rowForce (conf p)
  let d : Fin 3 → ℝ := ![A 10 2,A 9 2,A 15 0]
  let q : ℝ → Fin 3 → ℝ := fun t => p+t • d
  let Z : ℝ → Fin 20 → V := fun t => conf (q t)
  let D : Fin 20 → V := fun i => fderiv ℝ (fun u => conf u i) p d
  have qz : q 0 = p := by simp [q]
  have zz : Z 0 = conf p := by change conf (q 0) = conf p; rw [qz]
  have dq : HasDerivAt q d 0 :=
    (HasDerivAt.fun_add (hasDerivAt_const (0:ℝ) p) ((hasDerivAt_id' (0:ℝ)).smul_const d)).congr_deriv (by simp)
  have hd (i : Fin 20) : HasDerivAt (fun t => Z t i) (D i) 0 := by
    have h : HasFDerivAt (fun u => conf u i) (fderiv ℝ (fun u => conf u i) p) (q 0) := by
      rw [qz]; exact (conf_row_differentiable p hb i).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := fun u => conf u i) (l' := fderiv ℝ (fun u => conf u i) p) (f := q) (f' := d) 0 h dq
  have bounds (k : Fin 3) : -1 < p k ∧ p k < 1 := by
    fin_cases k
    · change -1 < p 0 ∧ p 0 < 1; constructor <;> linarith [hb.1.1,hb.1.2]
    · change -1 < p 1 ∧ p 1 < 1; constructor <;> linarith [hb.2.1.1,hb.2.1.2]
    · change -1 < p 2 ∧ p 2 < 1; constructor <;> linarith [hb.2.2.1,hb.2.2.2]
  have nh (k : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ), q t k ∈ Set.Icc (-1:ℝ) 1 := by
    have ht : Tendsto (fun t => q t k) (𝓝 (0:ℝ)) (𝓝 (q 0 k)) :=
      ((continuous_apply k).continuousAt.comp dq.continuousAt).tendsto
    rw [qz] at ht
    exact ht (Icc_mem_nhds (bounds k).1 (bounds k).2)
  have ht (i : Fin 20) : inner ℝ (Z 0 i) (D i) = 0 := by
    have eq1 : (fun t : ℝ => (1:ℝ)) =ᶠ[𝓝 0] (fun t => ‖Z t i‖^2) := by
      filter_upwards [Filter.eventually_all.mpr nh] with t h
      simp only [Z,conf_norm_range (q t) h i,one_pow]
    have e := ((hd i).norm_sq.congr_of_eventuallyEq eq1).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    linarith
  have vel (k : SymKey) (i : Fin 20) : symMap k (D i)=D (Action.perm k i) := by
    have hm : HasDerivAt (fun t => symMap k (Z t i)) (symMap k (D i)) 0 :=
      (symMap k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd i)
    have e : (fun t => symMap k (Z t i)) = (fun t => Z t (Action.perm k i)) := funext fun t => Action.rows (q t) k i
    rw [e] at hm
    exact hm.unique (hd _)
  have ds (i : Fin 20) (k : Fin 3) : HasDerivAt (fun t => Z t i k) (D i k) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : V => w k) (l' := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k)
      (f := fun t => Z t i) (f' := D i) 0 (PiLp.hasFDerivAt_apply (𝕜:=ℝ) (p:=2) (Z 0 i) k) (hd i)
  have param (k : Fin 3) : HasDerivAt (fun t => q t k) (d k) 0 := by
    change HasDerivAt (fun t : ℝ => p k+t*d k) (d k) 0
    exact (HasDerivAt.fun_add (hasDerivAt_const (0:ℝ) (p k)) ((hasDerivAt_id' (0:ℝ)).mul_const (d k))).congr_deriv (by simp)
  have v10 : D 10 2=d 0 := (ds 10 2).unique (param 0)
  have v9 : D 9 2=d 1 := (ds 9 2).unique (param 1)
  have v15 : D 15 0=d 2 := by
    have eq0 : (fun t => Z t 15 0) = (fun t => q t 2) := by
      funext t
      change 1*(q t 2)-0*(1*Real.sqrt (1-(q t 2)^2))=q t 2
      ring
    have hd15 := ds 15 0
    rw [eq0] at hd15
    exact hd15.unique (param 2)
  let W := fun i => D i-A i
  have wzero := equivariant_field_zero p hb W
    (fun k i => by dsimp only [W,A]; rw [map_sub,vel,candidate_force_action])
    (fun i => by change inner ℝ (conf p i) (D i-rowForce (conf p) i)=0; rw [inner_sub_right,rowForce_tangent had]; simpa [zz] using ht i)
    (show D 9 2-A 9 2=0 from sub_eq_zero.mpr v9)
    (show D 10 2-A 10 2=0 from sub_eq_zero.mpr v10)
    (show D 15 0-A 15 0=0 from sub_eq_zero.mpr v15)
  have hDA : D=A := funext (fun i => sub_eq_zero.mp (wzero i))
  have hE := hasDerivAt_energy (Z:=Z) (s:=0) (D:=D) (zz.symm ▸ had) hd ht
  have hcrit : HasFDerivAt (fun x => energy (conf x)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (q 0) := by rw [qz]; exact hc.2.2.2
  have sum0 : (∑ i, inner ℝ (A i) (A i))=0 := by
    have e := hE.unique (hcrit.comp_hasDerivAt 0 dq)
    simpa [zz,hDA,A] using e
  intro i
  exact inner_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp sum0 i (mem_univ i))
#print axioms stationary_of_restricted_critical
end
end T20
