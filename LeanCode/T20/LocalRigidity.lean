import T20.LocalEnergy
import T20.LocalFormRealize
import T20.GramDistance
import T20.VerifiedRoot
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace T20.Local
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace

private theorem radial_budget (X Z : Config) (hx : admissible X) (hz : admissible Z) :
    1000*(∑ i,(inner ℝ (X i) ((Z-X) i))^2) ≤ 250*(mass (Z-X))^2 := by
  let d := Z-X
  have row (i : Fin 20) : 1000*(inner ℝ (X i) (d i))^2 = 250*(‖d i‖^2)^2 := by
    rw [show inner ℝ (X i) (d i) = -‖d i‖^2/2 from inner_radial (hx.2 i) (hz.2 i)]
    ring
  calc
    _ = ∑ i, 1000*(inner ℝ (X i) (d i))^2 := mul_sum _ _ _
    _ = ∑ i, 250*(‖d i‖^2)^2 := sum_congr rfl fun i _ => row i
    _ = 250*∑ i,(‖d i‖^2)^2 := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg (fun i _ => sq_nonneg (‖d i‖))) (by norm_num)

private theorem form_lower (p : Fin 3 → ℝ) (hb : CandidateBox p)
    (near : ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104)
    (d : Config) (gauge : Gauge (conf p) d) :
    0.010 * mass d ≤ LocalForm.pairSum (conf p) d + 1000*∑ i,(inner ℝ (conf p i) (d i))^2 := by
  obtain ⟨u,hu,hp⟩ := Numeric.rootBoxParam p near
  let w := fun i => Numeric.narrow i (u i) (hu i)
  have pw : (fun i => (w i).real)=p := hp
  have row (i : Fin 20) : Numeric.vec (Numeric.rows w i.val) = conf p i := by
    rw [Numeric.numericRows_eq_conf,pw]
  have hr (i : Fin 20) (k : Fin 3) : (Numeric.at3 (Numeric.rows w i.val) k.val).real = conf p i k := by
    rw [←row i]
    fin_cases k <;> rfl
  have hg (i j : Fin 20) : (Numeric.gram (Numeric.rows w i.val) (Numeric.rows w j.val)).real = inner ℝ (conf p i) (conf p j) := by
    rw [Numeric.realGram,row i,row j]
  have hc (i j : Fin 20) (_ : i≠j) : (Numeric.charge w i.val j.val).real=‖conf p i-conf p j‖⁻¹ := by
    change (Real.sqrt (2-2*(Numeric.gram (Numeric.rows w i.val) (Numeric.rows w j.val)).real))⁻¹ = _
    rw [hg]
    have he := norm_sub_sq_real (conf p i) (conf p j)
    rw [conf_norm p hb i,conf_norm p hb j] at he
    rw [show 2-2*inner ℝ (conf p i) (conf p j) = ‖conf p i-conf p j‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hQ := Numeric.localQuadLower (Numeric.narrowEntryBounds u hu) (LocalForm.flat d)
  change _ ≤ ∑ i, ∑ j, LocalForm.flat d i * Numeric.symmetricForm w i j * LocalForm.flat d j at hQ
  rw [LocalForm.certifiedForm w (conf p) hr hg hc d gauge,LocalForm.flatMass] at hQ
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.010:ℝ) ≤ 0.0105-120/2^30)
    (sum_nonneg (fun i _ => sq_nonneg ‖d i‖))) hQ

theorem candidate_growth (p : Fin 3 → ℝ) (hc : critical p)
    (near : ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104) (Y : Config) (hy : admissible Y)
    (hnear : gramDistance Y Numeric.referenceConfig ≤ 0.005658) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, energy (conf p)+0.002*mass (Q ∘ Y-conf p) ≤ energy Y := by
  let X := conf p
  have hb : CandidateBox p := ⟨hc.1,hc.2.1,hc.2.2.1⟩
  have hx := conf_admissible p hb
  have gap := distance_to_candidate Y p near hnear
  have full : (∑ i,∑ j,(inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j))^2) ≤ 2*(0.00566:ℝ)^2 := by
    rw [full_gram_sq Y X hy hx]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr gap.le) (by norm_num)
  obtain ⟨Q,hg,hm⟩ := alignment_close (frame_candidate p hb) full
  let Z := Q ∘ Y
  have iso : Congruent Z Y := ⟨Q,Equiv.refl _,fun _ => rfl⟩
  have hz : admissible Z := admissible_congruent iso hy
  have hΔ (i j : Fin 20) (h : i < j) : |inner ℝ (Z i) (Z j)-inner ℝ (X i) (X j)| ≤ 0.00566 := by
    simpa only [Z,Function.comp_apply,Q.inner_map_map] using (coordinate_gap Y X h).trans gap.le
  have he := energy_difference X Z hx (stationary_of_restricted_critical p hc) hz
    (fun i j h => Numeric.chord_min_at_root hb near i j h) hΔ
  have hq := form_lower p hb near (Z-X) hg
  have hr := radial_budget X Z hx hz
  have hmass : 0 ≤ mass (Z-X) := sum_nonneg (fun i _ => sq_nonneg ‖(Z-X) i‖)
  refine ⟨Q,?_⟩
  rw [← energy_congruent iso]
  apply Remainder.local_growth hmass hm hq
  linarith only [he,hr]

theorem local_rigidity (p : Fin 3 → ℝ) (hc : critical p)
    (near : ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104)
    (Y : Config) (hy : admissible Y) (cost : energy Y ≤ energy (conf p))
    (loc : gramDistance Y Numeric.referenceConfig ≤ 0.005658) : Congruent Y (conf p) := by
  obtain ⟨Q,h⟩ := candidate_growth p hc near Y hy loc
  have zeroMass : mass (Q ∘ Y-conf p)=0 :=
    le_antisymm (by linarith only [cost,h]) (sum_nonneg (fun i _ => sq_nonneg ‖(Q ∘ Y-conf p) i‖))
  refine ⟨Q.symm,Equiv.refl _,?_⟩
  intro i
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(Q ∘ Y-conf p) i‖)).mp zeroMass i (mem_univ _)
  have eq : Q (Y i) = conf p i := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  exact (Q.symm_apply_eq.mpr eq.symm).symm
#print axioms local_rigidity
end
end T20.Local
