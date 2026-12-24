import T20.Gap.Wave

/-! Keep two of the 20 nonnegative root contributions. Each is evaluated
in the frame of the other anchor. -/
noncomputable section
namespace T20.Gap
open Real Rank T20.Inner T20.Separation Finset Bern CAP.ThreePoint

open scoped RealInnerProductSpace
variable {w : Witness} {Y : Config} {i j : I} {n : V}

def signed (Y : Config) (i j : I) (n : V) (k : I) :=
  √(1-gram Y i j ^ 2)*⟪n,Y k⟫

theorem bonus_bound (ha : admissible Y) (hw : w ∈ witnesses)
    (hij : i ≠ j) (ht : 0 < 1 - gram Y i j ^ 2) (hn : ⟪n,Y j⟫ = 0)
    (hf : Frame Y i (direction Y i j n))
    (hd : ∀ k, signed Y i j n k ^ 2 = det (gram Y i j) (gram Y i k) (gram Y j k)) :
    (∑ k ∈ others i j, bonus w (gram Y i j) (gram Y i k) (gram Y j k)
      (signed Y i j n k)) ≤ slice w Y i := by
  simp only [slice_eq,bonus,sum_add_distrib,sum_const,others_card hij,nsmul_eq_mul,Nat.cast_ofNat]
  rw [sum_comm]
  simp only [div_eq_mul_inv,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  let t := gram Y i j
  let b := block w m
  let e := tx w m t 0
  let g := tx w m t 1
  have a := mode_le (block_pos hw m) m e g (fun u v => hf.harmonic ha u v m.val)
  have d := mutual_eq ha w m hij ht hn
  have h : ∑ k ∈ others i j, gain w m t (gram Y i k) (gram Y j k) (signed Y i j n k) =
      ∑ k, act Y i j n w m k - act Y i j n w m j := by
    rw [← sub_zero (∑ k, act Y i j n w m k),← self_eq w m Y i j n,← sum_anchors hij]
    exact sum_congr rfl fun k hk =>
      (gain_eq w m ht (mem_erase.mp (mem_erase.mp hk).2).1.symm (hd k)).symm
  change (∑ k, act Y i j n w m k) - (pairing b e e + pairing b g g) ≤ _ at a
  change act Y i j n w m j - (pairing b e e + pairing b g g) = fee w m t at d
  rw [h]
  change _ + 18 * (fee w m t * 18⁻¹) ≤ _
  linarith only [a,d]

theorem slices (ha : admissible Y) (hw : w ∈ witnesses) (hij : i ≠ j) :
    slice w Y i + slice w Y j ≤ sum3 (roots w Y) :=
  have h := sum_nonneg (s := others i j) (fun k _ => slice_pos ha hw k)
  by
    rw [sum_anchors hij] at h
    change _ ≤ ∑ k, slice w Y k
    linarith only [h]

theorem both (ha : admissible Y) (hw : w ∈ witnesses) (hij : i ≠ j)
    (ht : 0 < 1 - gram Y i j ^ 2) {ε : ℝ} (hε : ε^2 = 1) :
    let t := gram Y i j
    let z := oriented (Y i) (Y j) ε
    (∑ k ∈ others i j, (bonus w t (gram Y i k) (gram Y j k) (signed Y i j z k) +
      bonus w t (gram Y j k) (gram Y i k) (signed Y i j z k))) ≤ sum3 (roots w Y) := by
  let z := oriented (Y i) (Y j) ε
  have hd : ∀ k, signed Y i j z k ^ 2 = det (gram Y i j) (gram Y i k) (gram Y j k) :=
    fun k => projected_square (ha.2 i) (ha.2 j) (ha.2 k) hε ht
  have a := bonus_bound ha hw hij ht (oriented_right (Y i) (Y j) ε)
    (frame_of_direction ha hε ht) hd
  have ht' : 0 < 1 - gram Y j i ^ 2 := by rw [exchange Y i j]; exact ht
  have hd' (k : I) : signed Y j i z k ^ 2 = det (gram Y j i) (gram Y j k) (gram Y i k) := by
    rw [signed,exchange Y i j,← signed,hd,det,det]
    ring
  have d := bonus_bound ha hw hij.symm ht' (oriented_left (Y i) (Y j) ε)
    (frame_other ha hε ht) hd'
  simp only [sum_add_distrib,signed] at a d ⊢
  rw [others_swap j i,exchange Y i j] at d
  exact (add_le_add a d).trans (slices ha hw hij)

#print axioms both
end T20.Gap
