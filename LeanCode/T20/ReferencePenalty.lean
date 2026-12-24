import T20.ReferenceHull
import T20.VerifiedRoot

namespace T20.ReferenceHull
open Numeric
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000

private theorem signed_real (x : ℤ) (d : ℕ) : (signed x d).real = (x:ℝ)/d := by
  cases x with
  | ofNat n => simp [signed,Value.rat,not_lt_of_ge (Int.ofNat_nonneg n)]
  | negSucc n => simp [signed,Value.rat,Value.sub,Value.nat,Int.natAbs]; ring

theorem target_real (i j : Fin 20) : (tval i j).real = (targetQ (orbit i j) : ℝ) := by
  norm_num [tval,signed_real,targetQ]

def evalExtra (rows : Array (ℚ × ℚ × ℚ)) (k : Nat) (t : ℝ) : ℝ :=
  let r := rows[k]!
  (r.1:ℝ) + (r.2.1:ℝ)*t + (r.2.2:ℝ)*t^2

private theorem eval_signed (r : ℚ) (rows : Array (ℚ × ℚ × ℚ)) (k : Nat) (t : ℝ)
    (h : agrees r rows[k]! (targetQ k)) :
    evalExtra rows k t = -(r:ℝ)*(t-(targetQ k:ℝ))^2 := by
  unfold agrees at h
  simp [evalExtra,h]
  ring

def pairCorrection (rows : Array (ℚ × ℚ × ℚ)) (Y : Config) : ℝ :=
  ∑ a : Fin 20 × Fin 20, if a.1 < a.2 then
    evalExtra rows (orbit a.1 a.2) (inner ℝ (Y a.1) (Y a.2)) else 0

private theorem correction_eq (rows : Array (ℚ × ℚ × ℚ)) (r : ℚ) (Y : Config)
    (h : ∀ k : Fin 26, agrees r rows[k.val]! (targetQ k)) :
    pairCorrection rows Y = -(r:ℝ)*‖Local.gramVector Y-target‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hc : a.1 < a.2
  · have hk : orbit a.1 a.2 < 26 := (match_terminal.2 a.1 a.2 hc).2.2
    simpa [hc,Local.gramVector,target,PiLp.sub_apply,target_real] using
      eval_signed r rows (orbit a.1 a.2) (inner ℝ (Y a.1) (Y a.2)) (h ⟨_,hk⟩)
  · simp [hc,Local.gramVector,target,PiLp.sub_apply]

theorem a45_correction (Y : Config) :
    pairCorrection a45Extra Y = -0.0003*‖Local.gramVector Y-target‖^2 := by
  convert correction_eq a45Extra (3/10000) Y (fun k => (extra_factors k).1) using 1; norm_num

theorem r8c_correction (Y : Config) :
    pairCorrection r8cExtra Y = -0.0002*‖Local.gramVector Y-target‖^2 := by
  convert correction_eq r8cExtra (2/10000) Y (fun k => (extra_factors k).2) using 1; norm_num

def centerQ (k : Nat) : ℚ := (centerNumerators[k]! : ℚ)/10^12

private theorem boxInclusion : ∀ k : Fin 26,
    r8cBounds[k.val]!.1 ≤ max a45Bounds[k.val]!.1 (centerQ k-1/5) ∧
    min a45Bounds[k.val]!.2 (centerQ k+1/5) ≤ r8cBounds[k.val]!.2 := by decide +kernel

def InBox (box : Array (ℚ × ℚ)) (Y : Config) : Prop :=
  ∀ i j : Fin 20, i < j →
    inner ℝ (Y i) (Y j) ∈ Set.Icc (box[orbit i j]!.1 : ℝ) (box[orbit i j]!.2 : ℝ)

theorem enters_r8c (Y : Config) (hy : admissible Y) (box : InBox a45Bounds Y)
    (coarse : Local.gramDistance Y referenceConfig < 0.342791) : InBox r8cBounds Y := by
  obtain ⟨p,crit,_,near⟩ := verified_critical_root
  intro i j ij
  have h := abs_le.mp (coord_close i j ij (center i j) (by simp))
  have h' := abs_lt.mp (Local.reference_band Y hy coarse p crit near ij)
  have center_eq : (center i j).real = (centerQ (orbit i j) : ℝ) := by norm_num [center,centerQ,signed_real]
  rw [center_eq] at h
  have hl : (centerQ (orbit i j):ℝ)-(1:ℝ)/5 ≤ inner ℝ (Y i) (Y j) := by linarith only [h.2,h'.1]
  have hu : inner ℝ (Y i) (Y j) ≤ (centerQ (orbit i j):ℝ)+1/5 := by linarith only [h.1,h'.2]
  have hk : orbit i j < 26 := (match_terminal.2 i j ij).2.2
  obtain ⟨ha,hb⟩ := boxInclusion (⟨orbit i j,hk⟩ : Fin 26)
  constructor
  · exact (show (r8cBounds[orbit i j]!.1:ℝ) ≤ max (a45Bounds[orbit i j]!.1:ℝ) ((centerQ (orbit i j):ℝ)-1/5) by simpa only [Rat.cast_max,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ha).trans (max_le (box i j ij).1 hl)
  · exact (le_min (box i j ij).2 hu).trans (show min (a45Bounds[orbit i j]!.2:ℝ) ((centerQ (orbit i j):ℝ)+1/5) ≤ (r8cBounds[orbit i j]!.2:ℝ) by simpa only [Rat.cast_min,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hb)

/-- A45 and R8c are needed only as lower bounds on their actual pairwise
polynomial objectives. All conversions, reference errors and box inclusions are checked. -/
theorem localization_of_comparisons (Y : Config) (hy : admissible Y)
    (hE : energy Y ≤ 150.881568334) (box : InBox a45Bounds Y)
    (a45 : 150.881533082532498892 ≤ energy Y + pairCorrection a45Extra Y)
    (r8c : InBox r8cBounds Y → 150.881568327600213190 ≤ energy Y + pairCorrection r8cExtra Y) :
    Local.gramDistance Y referenceConfig < 0.005658 := by
  rw [a45_correction] at a45
  have coarse := a45_radius Y target hE target_close (by linarith only [a45])
  have fine := r8c (enters_r8c Y hy box coarse)
  rw [r8c_correction] at fine
  exact r8c_radius Y target hE target_close (by linarith only [fine])

#print axioms localization_of_comparisons
end
end T20.ReferenceHull
