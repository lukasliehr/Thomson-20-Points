import T20.GeometryPoleCharge
namespace T20.Valence.Data
open T20.Inner Rank Finset Separation
noncomputable section
variable (D : Data) (Y : Config) (M : Mark)
theorem radial_le_fee (hv : M.Valid D) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) {i j : I} (h : i < j) :
    D.base Y i j + rootPair (D.corrected Y) i j ≤ ‖Y i - Y j‖⁻¹ := by
  rw [D.pair_eq Y h.ne ha]
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hcl : D.classes j ≠ 2 := kind_ne D.d hj
  have hp := hv.radial (D.classes i) (D.classes j) (fun h => hcl h.2)
    (gram Y i j) ⟨gram_neg_one ha i j,hc i j h.ne⟩
  rw [rootlen ha] at hp
  linarith only [hp]

theorem term_le_fee (hv : M.Valid D) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) {i j k : I}
    (h : i ≠ j) (g : i ≠ k) :
    D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  rw [corrected, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, D.S_eq Y h g, mixed_eq _ _ h, term]
  have ht := hv.inv (gram Y i k) ⟨gram_neg_one ha i k,hc _ _ g⟩
  rw [rootlen ha] at ht
  have hb : |D.weight (D.classes i) (D.classes j) (gram Y i j)| ≤
      norm1 (D.directed (D.classes i) (D.classes j)) :=
    scaled_bound _ (arg_abs ⟨gram_neg_one ha i j,hc _ _ h⟩)
  simpa only [weights, force, neg_mul, sub_neg_eq_add] using
    add_le_add_right (estimate (mixed_abs ha i j k) hb ht)
      (D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k))

theorem on_sorted_fee (hv : M.Valid D) (ha : admissible Y) (hd : D.domain Y)
    {i j k : I} (h : i < j) (g : j < k) :
    M.charges (D.classes i) (D.classes j) (D.classes k)
      (gram Y i j) (gram Y i k) (gram Y j k) ≤ D.slack (D.classes i) (D.classes j) (D.classes k)
      (gram Y i j) (gram Y i k) (gram Y j k) := by
  rcases ordered_classes (d:=D.d) h g with ⟨hi, p⟩ | ⟨hi,e,f,t⟩
  · have hcheck : M.Checked D (D.classes i) (D.classes j) (D.classes k) := by
      rcases p with ⟨b,c⟩ | ⟨b,c⟩ | ⟨b,c⟩ <;>
        simp only [classes, hi, kind_zero, b, c] <;> first | exact hv.both | exact hv.first | exact hv.neither
    exact hcheck Y ha i j k (hd i j h) (hd i k (h.trans g)) (hd j k g)
  · unfold classes
    rw [D.ordinary e f t]
    have hh := hv.ordinary Y ha i j k
      (by simpa [classes, edge, e, f] using! hd i j h)
      (by simpa [classes, edge, e, t] using! hd i k (h.trans g))
      (by simpa [classes, edge, f, t] using! hd j k g)
    simpa [Mark.charges,Mark.fee,e,f,t] using hh

theorem mixed_bound_fee (hv : M.Valid D) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778)
    {i j k : I} (h : i < j) (g : j < k) :
    rootMixed (D.corrected Y) i j k ≤
      D.mixed (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  have ht : ∀ i j k, i ≠ j → i ≠ k → D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) :=
    fun _ _ _ hi hj => D.term_le_fee Y M hv ha hc hi hj
  have hn := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (ht i j k h.ne (h.trans g).ne) (ht i k j (h.trans g).ne h.ne))
      (ht j i k h.ne' g.ne)) (ht j k i g.ne h.ne'))
    (ht k i j (h.trans g).ne' g.ne')) (ht k j i g.ne' (h.trans g).ne')
  simpa only [rootMixed, mixed, show gram Y j i = gram Y i j from real_inner_comm _ _,
    show gram Y k i = gram Y i k from real_inner_comm _ _,
    show gram Y k j = gram Y j k from real_inner_comm _ _] using hn

theorem claim_fee (hv : M.Valid D) (ha : admissible Y) (hd : D.domain Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778)
    (i j k : I) (h : i < j) (g : j < k) :
    D.bound i j k + M.charges (D.classes i) (D.classes j) (D.classes k)
      (gram Y i j) (gram Y i k) (gram Y j k) + rootMixed (D.corrected Y) i j k ≤
      shares (D.distributed Y) i j k + 0 := by
  have hs := D.on_sorted_fee Y M hv ha hd h g
  have hm := D.mixed_bound_fee Y M hv ha hc h g
  unfold slack at hs
  change D.constant _ _ _ + M.charges _ _ _ _ _ _ + _ ≤
    D.share (D.classes i) (D.classes j) (D.classes k) (gram Y i j) +
    D.share (D.classes i) (D.classes k) (D.classes j) (gram Y i k) +
    D.share (D.classes j) (D.classes k) (D.classes i) (gram Y j k) + 0
  linarith only [hs,hm]

def markedSum :=
  ∑ j, if D.classes j=0 then M.price*(gram Y 0 j-M.mean) else 0

private theorem restore_fee :
    triples (fun i j k => M.charges (D.classes i) (D.classes j) (D.classes k)
      (gram Y i j) (gram Y i k) (gram Y j k)) = D.markedSum Y M := by
  let f : Triple := fun i j _ => M.fee (D.classes i) (D.classes j) (gram Y i j)
  change triples (shares f) = _
  rw [← share_identity]
  have row (i j : I) : (if i<j then shareSum f i j else 0) =
      if i=0 then (if D.classes j=0 then M.price*(gram Y 0 j-M.mean) else 0) else 0 := by
    by_cases hi : i=0
    · subst i
      by_cases hj : j=0
      · subst j; simp [classes,kind_zero]
      · have hlt : (0:I)<j := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj)
        rw [if_pos hlt,show shareSum f 0 j=18*M.fee (D.classes 0) (D.classes j) (gram Y 0 j) from Data.fifteen (Ne.symm hj) _]
        by_cases e : kind D.d j=0 <;> simp [Mark.fee,classes,kind_zero,e] <;> ring
    · by_cases hij : i<j
      · simp [hi,hij,shareSum,f,Mark.fee,classes,kind_ne D.d hi]
      · simp [hi,hij]
  simp only [pairs,row,markedSum]
  simp

theorem energy_fee (hv : M.Valid D) (hb : balanced D.d = true) (ha : admissible Y)
    (hs : stationary Y) (hd : D.domain Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) :
    (D.income:ℝ)/2^48 + D.markedSum Y M ≤ energy Y := by
  have hp (i j : I) (h : i < j) : shareSum (D.distributed Y) i j +
      rootPair (D.corrected Y) i j + D.zpair Y i j ≤ ‖Y i - Y j‖⁻¹ + 0 + 0 := by
    have he : shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j :=
      if hi : i = 0 then by subst i; exact D.from_pole Y hb h.ne'
      else D.others Y h hi
    linarith only [he, D.radial_le_fee Y M hv ha hc h]
  have ht := account (Y:=Y) (D.distributed Y) (rootMixed (D.corrected Y)) (fun i j k => D.bound i j k + M.charges (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k))
    (fun _ _ _ => 0) (rootPair (D.corrected Y)) (D.zpair Y) (fun _ _ => 0) (fun _ _ => 0)
    (rootConst (D.corrected Y)) 0
    (corrected_pos ha hs (D.roots Y) (D.weights Y))
    (D.zone_pos Y ha) hp (D.claim_fee Y M hv ha hd hc)
  simpa only [triples_add,D.restore_fee,D.income_eq, D.zero Y, show pairs (fun _ _ => 0) = 0 by simp [pairs],
    show triples (fun _ _ _ => 0) = 0 by simp [triples], sub_zero, add_zero] using ht

end
end T20.Valence.Data
