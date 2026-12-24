import T20.SepInitial
import T20.Stationary

/-! Anchor force projections for the last three upper bands and the gap in C03. -/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Separation

def coul (t : ℝ) : ℝ := (Real.sqrt (2-2*t))⁻¹

theorem inner_sq_le (v w : V) : ⟪v,w⟫^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using real_inner_mul_inner_self_le v w

theorem gram_map (Y : Config) (g : V ≃ₗᵢ[ℝ] V) : gram (g ∘ Y) = gram Y :=
  funext fun i => funext fun j => g.inner_map_map (Y i) (Y j)

abbrev Label := Fin 20
def others (i j : Label) := (univ.erase i).erase j

theorem others_card {i j : Label} (hij : i ≠ j) : (others i j).card = 18 := by
  simp [others, card_erase_of_mem, Ne.symm hij]

theorem others_swap (i j : Label) : others i j = others j i := by
  ext k
  simp [others,and_comm]

def forceProj (Y : Config) (i j k : Label) : ℝ :=
  (gram Y j k - gram Y i j * gram Y i k) * (‖Y i - Y k‖⁻¹)^3

def residual (Y : Config) (i j k : Label) : ℝ :=
  forceProj Y i j k + forceProj Y j i k

theorem gram_symm (Y : Config) (i j : Label) : gram Y i j = gram Y j i :=
  real_inner_comm (Y j) (Y i)

theorem gram_one {Y : Config} (ha : admissible Y) (i : Label) : gram Y i i = 1 := by
  simp [gram, ha.2]

theorem proj_sum {Y : Config} (hs : stationary Y) (i j : Label) :
    ∑ k, forceProj Y i j k = 0 := by
  have hi := congrArg (fun x : V => ⟪Y j,x⟫) (hs i)
  simpa only [forceProj, gram, inner_sum, real_inner_smul_right, inner_sub_right, inner_zero_right,
    real_inner_comm (Y i) (Y j), mul_comm] using hi

theorem proj_self (Y : Config) (i j : Label) : forceProj Y i j i = 0 := by
  simp [forceProj]

theorem proj_anchor {Y : Config} (ha : admissible Y) {i j : Label} (hij : i ≠ j) :
    2 * forceProj Y i j j = (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hij))
  rw [forceProj, gram_one ha, gram_chord ha]
  field_simp
  ring

theorem sum_anchors {i j : Label} (hij : i ≠ j) (f : Label → ℝ) :
    ∑ k ∈ others i j, f k = ∑ k, f k - f i - f j := by
  rw [others, sum_erase_eq_sub (by simp [Ne.symm hij] : j ∈ univ.erase i),
    sum_erase_eq_sub (mem_univ i)]

theorem anchor_balance {Y : Config} (ha : admissible Y) (hs : stationary Y)
    {i j : Label} (hij : i ≠ j) :
    (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ + ∑ k ∈ others i j, residual Y i j k = 0 := by
  simp only [residual, sum_add_distrib, sum_anchors hij, proj_sum hs, proj_self]
  have h := proj_anchor ha hij.symm
  rw [gram_symm Y j i, norm_sub_rev (Y j) (Y i)] at h
  linarith only [h, proj_anchor ha hij]

theorem anchor_projection {Y : Config} (ha : admissible Y) (i j k : Label) :
    (gram Y i k + gram Y j k)^2 ≤ 2+2*gram Y i j ∧
    (gram Y i k - gram Y j k)^2 ≤ 2-2*gram Y i j := by
  have hp := inner_sq_le (Y i + Y j) (Y k)
  have hm := inner_sq_le (Y i - Y j) (Y k)
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left, ha.2,
    one_pow, mul_one] at hp hm
  exact ⟨hp.trans_eq (by unfold gram; ring), hm.trans_eq (by unfold gram; ring)⟩


def restEnergy (Y : Config) (i j : Label) : ℝ :=
  (∑ k ∈ others i j, ∑ l ∈ others i j, ‖Y k - Y l‖⁻¹) / 2

theorem rest_split (Y : Config) {i j : Label} (hij : i ≠ j) :
    energy Y = ‖Y i - Y j‖⁻¹ + restEnergy Y i j +
      ∑ k ∈ others i j, (‖Y i - Y k‖⁻¹ + ‖Y j - Y k‖⁻¹) := by
  simp only [restEnergy, sum_anchors hij, sum_sub_distrib, sum_add_distrib, sub_self, norm_zero,
    inv_zero, norm_sub_rev (Y j) (Y i)]
  have sym (q : Label) : ∑ l, ‖Y l - Y q‖⁻¹ = ∑ l, ‖Y q - Y l‖⁻¹ :=
    sum_congr rfl fun l _ => by rw [norm_sub_rev]
  linarith only [twice_energy Y, sym i, sym j]

theorem inv_coul {Y : Config} (hy : admissible Y) (i j : Label) :
    coul (gram Y i j) = ‖Y i - Y j‖⁻¹ := by
  rw [gram_chord hy, coul, show 2-2*(1-‖Y i - Y j‖^2/2) = ‖Y i - Y j‖^2 by ring,
    Real.sqrt_sq (norm_nonneg _)]


end T20.Separation
