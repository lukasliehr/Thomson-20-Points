import T20.Minimizer
import T20.LocalProcrustes

/-! Alignment with the prescribed radius in §2. -/
noncomputable section
namespace T20.Local
open scoped RealInnerProductSpace
open Finset

open Matrix

def Frame (X : Config) : Prop := ∀ z : V, 6.64 * ‖z‖^2 ≤ ∑ i, ⟪X i,z⟫^2
def Gauge (X d : Config) : Prop := ∀ k l : Fin 3, ∑ i, d i k*X i l = ∑ i, d i l*X i k


theorem inner_sq_bound (x y : V) : ⟪x, y⟫^2 ≤ ‖x‖^2 * ‖y‖^2 := by
  simpa only [sq_abs, mul_pow] using
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (abs_real_inner_le_norm x y)

private theorem dot_inner (x y : V) : Align.dot x.ofLp y.ofLp = ⟪x, y⟫ := by
  simp [Align.dot, PiLp.inner_apply, mul_comm]

private theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) :
    ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply,
    star_trivial, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

private def orthEquiv {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f
    (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
       simp only [toLpLin_apply, mulVec_mulVec,
         (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)

private theorem gauge_sub {X Z : Config}
    (hs : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k) :
    Gauge X (Z - X) :=
  fun k l => by simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, sum_sub_distrib,
    hs k l, mul_comm (X _ k) (X _ l)]

private theorem frame_sum {X : Config} (hf : Frame X) (d : Config) :
    6.64 * (∑ i, ‖d i‖^2) ≤ ∑ i, ∑ j, ⟪X i, d j⟫^2 :=
  calc
    _ = ∑ j, 6.64 * ‖d j‖^2 := mul_sum _ _ _
    _ ≤ ∑ j, ∑ i, ⟪X i, d j⟫^2 := sum_le_sum fun j _ => hf (d j)
    _ = _ := sum_comm

theorem inner_sum_bound (d : Config) :
    ∑ i, ∑ j, ⟪d i, d j⟫^2 ≤ (∑ i, ‖d i‖^2)^2 :=
  calc
    _ ≤ ∑ i, ∑ j, ‖d i‖^2 * ‖d j‖^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => inner_sq_bound _ _
    _ = _ := by rw [sq (∑ i, ‖d i‖^2), sum_mul_sum]

private def RadiusCondition (δ r : ℝ) : Prop :=
  ∀ {D A B G : ℝ}, 0 ≤ D → 6.64 * D ≤ A → B ≤ D^2 → 2/3 * A ≤ G →
    2 * A - B ≤ G → G ≤ 2 * δ^2 → D ≤ r

private theorem aligned_radius {δ r : ℝ} (h : RadiusCondition δ r) {X Z : Config} (hf : Frame X)
    (hs : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k)
    (hp : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, Z i k * X i l)
    (hδ : (∑ i, ∑ j, (⟪Z i, Z j⟫ - ⟪X i, X j⟫)^2) ≤ 2*(δ)^2) :
    ∑ i, ‖(Z - X) i‖^2 ≤ r :=
  let x := fun i => (X i).ofLp
  let z := fun i => (Z i).ofLp
  let hp' := Align.procrustes x z hs hp
  let hd : ∀ i, Align.dsub z x i = ((Z-X) i).ofLp := fun _ => rfl
  h (sum_nonneg fun _ _ => sq_nonneg _) (frame_sum hf (Z - X))
    (inner_sum_bound (Z - X))
    (by simpa only [hd, x, z, dot_inner] using hp'.1)
    (by simpa only [hd, x, z, dot_inner] using hp'.2) hδ

/-- The optimal orthogonal transformation makes the displacement orthogonal
to rotations and puts it inside the radius required by the local certificate. -/
private theorem align_aux {δ r : ℝ} (h : RadiusCondition δ r) {X Y : Config} (hf : Frame X)
    (hδ : (∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫)^2) ≤ 2*(δ)^2) :
    ∃ Q : V ≃ₗᵢ[ℝ] V,
      Gauge X (Q ∘ Y - X) ∧ ∑ i, ‖(Q ∘ Y - X) i‖^2 ≤ r :=
  let ⟨U, hU, hs, hp⟩ := Align.exists_align (fun i => (Y i).ofLp) (fun i => (X i).ofLp)
  let Q := orthEquiv hU
  let Z : Config := Q ∘ Y
  let hs' : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k := hs
  let hp' : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, Z i k * X i l := hp
  ⟨Q, gauge_sub hs', aligned_radius h hf hs' hp'
    (by simpa only [Z, Function.comp_apply, Q.inner_map_map] using hδ)⟩

theorem alignment_close {X Y : Config} (hf : Frame X)
    (hδ : (∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫)^2) ≤ 2*(0.00566:ℝ)^2) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge X (Q ∘ Y - X) ∧ ∑ i, ‖(Q ∘ Y - X) i‖^2 ≤ 0.000005 := by
  apply align_aux _ hf hδ
  intro D A B G hD hF hB h₁ h₂ hδ'
  have coarse : D ≤ 0.001 := by nlinarith only [hF,h₁,hδ']
  by_contra! bad
  have hn := mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ 2*6.64 - (D+0.000005) by linarith only [coarse])
  nlinarith only [hn,hF,hB,h₂,hδ']

theorem alignment_band {X Y : Config} (hf : Frame X)
    (hδ : (∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫)^2) ≤ 2*(0.342794:ℝ)^2) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge X (Q ∘ Y - X) ∧ ∑ i, ‖(Q ∘ Y - X) i‖^2 ≤ 0.019 := by
  apply align_aux _ hf hδ
  intro D A B G hD hF hB h₁ h₂ hδ'
  have coarse : D ≤ 0.06 := by nlinarith only [hF,h₁,hδ']
  by_contra! bad
  have hn := mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ 2*6.64 - (D+0.019) by linarith only [coarse])
  nlinarith only [hn,hF,hB,h₂,hδ']

#print axioms alignment_close
end T20.Local
