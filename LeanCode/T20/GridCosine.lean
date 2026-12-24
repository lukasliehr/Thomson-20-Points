import T20.SupportGrid
import Mathlib.Tactic
namespace T20.Support8
noncomputable section
def edgeWeight (u : ℝ) := (0.778-u)/(0.778-0.273608)
def chordCos (u v w : ℝ) := (1+u-v-w)/(Real.sqrt (2-2*v)*Real.sqrt (2-2*w))
def rCos (i j k : Node) (field : ℕ) := readI32 (FacePilot.Data.node i) ((j.val*9+k.val)*16+4+field)
def coords (i j k : Node) (axis : Fin 3) : ℚ × ℚ × ℚ :=
  if axis=0 then (knots i,knots j,knots k) else if axis=1 then (knots j,knots k,knots i) else (knots k,knots i,knots j)
def cosCut (i j k : Node) (axis : Fin 3) (e : Fin 4) : Prop :=
  let (u,v,w) := coords i j k axis
  let A := (1+u-v-w)*((0.778-u)/(0.778-0.273608))^(2*e.val+1)
  let g := (2-2*v)*(2-2*w)
  let b := (rCos i j k (axis.val*4+e.val):ℚ)/S
  0 < 2-2*v ∧ 0 < 2-2*w ∧
    (if 0 ≤ A then 0 ≤ b ∧ A^2 ≤ b^2*g else 0 ≤ b ∨ b^2*g ≤ A^2)
instance (i j k axis e) : Decidable (cosCut i j k axis e) := by unfold cosCut; dsimp; infer_instance

private theorem cmp {A g b : ℝ} (hg : 0<g)
    (hv : if 0 ≤ A then 0 ≤ b ∧ A^2 ≤ b^2*g else 0 ≤ b ∨ b^2*g ≤ A^2) : A/Real.sqrt g ≤ b := by
  have hs := Real.sqrt_pos.mpr hg
  apply (div_le_iff₀ hs).mpr
  have sqr : (b*Real.sqrt g)^2=b^2*g := by rw [mul_pow,Real.sq_sqrt hg.le]
  split at hv
  · exact le_of_sq_le_sq (sqr ▸ hv.2) (mul_nonneg hv.1 hs.le)
  · rename_i neg
    rcases hv with pos|sq
    · exact (le_of_not_ge neg).trans (mul_nonneg pos hs.le)
    · by_cases pos : 0 ≤ b
      · exact (le_of_not_ge neg).trans (mul_nonneg pos hs.le)
      · nlinarith only [sq,sqr,lt_of_not_ge pos,lt_of_not_ge neg,hs,
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) hs.le]

theorem cosCut_sound {i j k : Node} {axis : Fin 3} {e : Fin 4} (ok : cosCut i j k axis e) :
    let (u,v,w) := coords i j k axis
    (edgeWeight (u:ℝ))^(2*e.val+1)*chordCos (u:ℝ) (v:ℝ) (w:ℝ) ≤ (rCos i j k (axis.val*4+e.val):ℝ)/S := by
  generalize he : coords i j k axis = xyz at *
  obtain ⟨u,v,w⟩ := xyz
  let A : ℚ := (1+u-v-w)*((0.778-u)/(0.778-0.273608))^(2*e.val+1)
  let g : ℚ := (2-2*v)*(2-2*w)
  let b : ℚ := (rCos i j k (axis.val*4+e.val):ℚ)/S
  unfold cosCut at ok
  rw [he] at ok
  change 0 < 2-2*v ∧ 0 < 2-2*w ∧ (if 0 ≤ A then 0 ≤ b ∧ A^2 ≤ b^2*g else 0 ≤ b ∨ b^2*g ≤ A^2) at ok
  have gv : (0:ℝ)<2-2*(v:ℝ) := by exact_mod_cast ok.1
  have gw : (0:ℝ)<2-2*(w:ℝ) := by exact_mod_cast ok.2.1
  have hg : (0:ℝ)<(g:ℝ) := by dsimp [g]; push_cast; exact mul_pos gv gw
  have cut : (A:ℝ)/Real.sqrt (g:ℝ) ≤ (b:ℝ) := by
    apply cmp hg
    by_cases ha : 0 ≤ A
    · have hk := (if_pos ha).mp (show _ from ok.2.2)
      have ha' : (0:ℝ) ≤ (A:ℝ) := by exact_mod_cast ha
      rw [if_pos ha']
      exact ⟨by exact_mod_cast hk.1,by exact_mod_cast hk.2⟩
    · have ha' : ¬(0:ℝ) ≤ (A:ℝ) := by exact_mod_cast ha
      rw [if_neg ha']
      have hk := ok.2.2
      rw [if_neg ha] at hk
      rcases hk with hz|hz
      · left; exact_mod_cast hz
      · right; exact_mod_cast hz
  change (edgeWeight (u:ℝ))^(2*e.val+1)*chordCos (u:ℝ) (v:ℝ) (w:ℝ) ≤ _
  dsimp only [A,g,b] at cut
  push_cast at cut
  rw [Real.sqrt_mul gv.le] at cut
  unfold edgeWeight chordCos
  convert cut using 1 <;> ring
end
end T20.Support8
