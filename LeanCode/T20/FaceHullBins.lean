import T20.FaceBinning
import T20.FaceQueue
namespace T20.FaceBinning
open Finset CaseGeometry
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem thresholds : (∀ i : Fin 64, i.val < 2 → qk 16 (i.val+1) < 5921/20000) ∧
    (∀ i : Fin 64, i.val < 16 → qk 16 (i.val+1) ≤ 425/1000) ∧
    (∀ i : Fin 64, 16 ≤ i.val → 425/1000 ≤ qk 16 i.val) ∧
    (∀ i : Fin 64, i.val < 63 → qk 16 (i.val+1) < 389/500) := by decide +kernel
theorem weak_iff (t : ℝ) (hl : 5921/20000 ≤ t) (hu : t ≤ 389/500) (l : Level) :
    lower l (bin t hl) < sub l ↔ t < 0.425 := by
  rw [(grids l (bin t hl)).2.2.2.2.2.1]
  have ob := owned t hl hu
  rw [show (0.425:ℝ) = ((425/1000:ℚ):ℝ) by norm_num]
  constructor
  · intro h
    exact (ob.2.2 (by omega)).trans_le (Rat.cast_le.mpr (thresholds.2.1 (bin t hl) h))
  · intro h
    by_contra! hi
    have e := thresholds.2.2.1 (bin t hl) hi
    exact h.not_ge ((Rat.cast_le.mpr e).trans ob.1)

theorem startBin (t : ℝ) (hl : 5921/20000 ≤ t) (hu : t ≤ 389/500) : 2 ≤ (bin t hl).val := by
  by_contra! h
  have q := thresholds.1 (bin t hl) h
  have e := (owned t hl hu).2.1
  have z := (Rat.cast_lt (K := ℝ)).mpr q
  rw [show ((5921/20000:ℚ):ℝ) = 5921/20000 by norm_num] at z
  exact z.not_ge (hl.trans e)

theorem lastBin (hl : (5921/20000:ℝ) ≤ 389/500) : (bin (389/500) hl).val = 63 := by
  by_contra! h
  let i := bin (389/500) hl
  have hi : i.val < 63 := by have := i.isLt; change i.val ≠ 63 at h; omega
  have e := (owned (389/500) hl le_rfl).2.1
  have z := (Rat.cast_lt (K := ℝ)).mpr (thresholds.2.2.2 i hi)
  rw [show ((389/500:ℚ):ℝ) = 389/500 by norm_num] at z
  exact z.not_ge e

def fraction (l : Level) (k : Nat) (t : ℝ) :=
  (t-(qk (sub l) k:ℝ))/((qk (sub l) (k+1):ℝ)-(qk (sub l) k:ℝ))
theorem interpolate (l : Level) (t : ℝ) (hl : 5921/20000 ≤ t) (hu : t ≤ 389/500) :
    let k := lower l (bin t hl)
    fraction l k t ∈ Set.Icc 0 1 ∧ GridSupport.lerp (fraction l k t) (GridAngle.knot (sub l) k)
      (GridAngle.knot (sub l) (k+1)) = t := by
  let k := lower l (bin t hl)
  have pos : (0:ℝ) < (qk (sub l) (k+1):ℝ) - (qk (sub l) k:ℝ) := sub_pos.mpr (Rat.cast_lt.mpr (grids l (bin t hl)).2.2.2.1)
  have b := all_levels t hl hu l
  refine ⟨⟨div_nonneg (sub_nonneg.mpr b.1) pos.le,(div_le_one pos).mpr (by linarith only [b.2.1])⟩,?_⟩
  change GridSupport.lerp (fraction l k t) (GridAngle.knot (sub l) k) (GridAngle.knot (sub l) (k+1)) = t
  simp only [← grid_real,GridSupport.lerp,fraction]
  field_simp [show (qk (sub l) (k+1):ℝ) - (qk (sub l) k:ℝ) ≠ 0 from pos.ne']
  ring

structure EdgeList (m : Nat) where
  left : Fin 54 → Label
  right : Fin 54 → Label
  order : ∀ e,left e<right e
  adjacent : ∀ e, CaseGeometry.adjacent m (left e) (right e) = true

theorem edgeBand {m Y} (h : Hull m Y) (edges : EdgeList m) (e : Fin 54) :
    let t := product Y (edges.left e) (edges.right e)
    5921/20000 ≤ t ∧ t ≤ 389/500 := by
  have a := edges.adjacent e
  change (Pair.adj m (edges.left e).val).testBit (edges.right e).val = true at a
  have cb := h.pairs (edges.left e) (edges.right e) (edges.order e)
  have id0 : Pair.slot m (edges.left e).val (edges.right e).val = 0 := by simp [Pair.slot,a]
  simp only [id0,Pair.Bern.productBand] at cb
  norm_num at cb ⊢
  exact cb

def assignment {m Y} (h : Hull m Y) (edges : EdgeList m) (e : Fin 54) : Fin 64 :=
  bin (product Y (edges.left e) (edges.right e)) (edgeBand h edges e).1
theorem hull_cells {m Y} (h : Hull m Y) (edges : EdgeList m) (e : Fin 54) (l : Level) :
    belongs l (lower l (assignment h edges e)) (product Y (edges.left e) (edges.right e)) :=
  all_levels _ (edgeBand h edges e).1 (edgeBand h edges e).2 l
#print axioms hull_cells
end
end T20.FaceBinning
