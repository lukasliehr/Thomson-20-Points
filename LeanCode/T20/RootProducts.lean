import T20.FrameReference
import T20.NarrowBounds
namespace T20.Numeric
open scoped BigOperators
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

/-- Numerical C02 data transported to the actual vectors in the literal showcase. -/
theorem product_at_root {p : Fin 3 → ℝ} (hp : ∀ i, |p i-seed i| ≤ 1/(10:ℝ)^104) (i j : Fin 20) (hij : i < j) :
    |inner ℝ (conf p i) (conf p j) - inner ℝ (referenceConfig i) (referenceConfig j)| ≤ 1/(10:ℝ)^101 ∧
    inner ℝ (conf p i) (conf p j) < 694/1000 := by
  obtain ⟨u,hu,hv⟩ := rootBoxParam p hp
  let w := fun k => narrow k (u k) (hu k)
  let t := gram (rows w i.val) (rows w j.val)
  let tn := gram (rows nominal i.val) (rows nominal j.val)
  let ref := gram (referencePoint i.val) (referencePoint j.val)
  let tol := Value.rat 1 (10^101)
  have hb (k) : (w k).ball = (nominal k).ball := rfl
  have htb : t.ball=tn.ball := gramBall (rowsBall hb i.val) (rowsBall hb j.val)
  have hrow := List.all_eq_true.mp productChecks i.val (List.mem_range.mpr i.isLt)
  have hcell := List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt)
  have hfalse : decide (j.val ≤ i.val) = false := decide_eq_false (not_le_of_gt hij)
  simp only [hfalse,Bool.false_or] at hcell
  unfold productCheck at hcell
  simp only [Bool.and_eq_true_iff] at hcell
  have hh1 : (ref.sub tol).ltTest tn = true := hcell.1.1.1
  have hh2 : tn.ltTest (ref.add tol) = true := hcell.1.1.2
  have hh3 : tn.ltTest (Value.rat 694 1000) = true := hcell.1.2
  have hl : (ref.sub tol).ltTest t = true := by simpa only [Value.ltTest,Value.sub,htb] using hh1
  have hr : t.ltTest (ref.add tol) = true := by simpa only [Value.ltTest,Value.sub,htb] using hh2
  have ht : t.ltTest (Value.rat 694 1000) = true := by simpa only [Value.ltTest,Value.sub,htb] using hh3
  have hlow := Value.lt_of_test _ _ hl
  have hhigh := Value.lt_of_test _ _ hr
  have hmax := Value.lt_of_test _ _ ht
  have hx : (fun k => (w k).real)=p := hv
  have he : t.real = inner ℝ (conf p i) (conf p j) := by
    dsimp only [t]; rw [realGram,numericRows_eq_conf,numericRows_eq_conf,hx]
  have href : ref.real = inner ℝ (referenceConfig i) (referenceConfig j) := realGram _ _
  have htol : tol.real = 1/(10:ℝ)^101 := by norm_num [tol,Value.rat]
  change ref.real-tol.real < t.real at hlow
  change t.real < ref.real+tol.real at hhigh
  rw [href,htol,he] at hlow hhigh
  constructor
  · exact abs_le.mpr ⟨by linarith only [hlow],by linarith only [hhigh]⟩
  · rw [he] at hmax
    convert hmax using 1 <;> norm_num [Value.rat]

theorem chord_min_at_root {p : Fin 3 → ℝ} (hb : CandidateBox p) (hp : ∀ i, |p i-seed i| ≤ 1/(10:ℝ)^104)
    (i j : Fin 20) (hij : i < j) : 0.61 ≤ ‖conf p i-conf p j‖^2 := by
  rw [norm_sub_sq_real,conf_norm p hb i,conf_norm p hb j]
  linarith [(product_at_root hp i j hij).2]
#print axioms product_at_root
end
end T20.Numeric
