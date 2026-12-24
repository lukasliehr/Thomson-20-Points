import T20.Contact.KernelCharge
namespace T20.Counts.Data
open T20.Inner Rank
noncomputable section
variable {D : Data} {Y : Config} {i j k : I}
theorem Inputs.mixed_bound (h : D.Inputs Y) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    rootMixed (D.corrected Y) i j k ≤ D.mixed (tag Y i j) (tag Y i k) (tag Y j k) :=
  have h₁ := h.corner a b
  have h₂ := h.corner b a
  have h₃ := h.corner a.symm c
  have h₄ := h.corner c a.symm
  have h₅ := h.corner b.symm c.symm
  have h₆ := h.corner c.symm b.symm
  by
    simp only [tag_swap Y j i,tag_swap Y k i,tag_swap Y k j] at h₂ h₃ h₄ h₅ h₆
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆


theorem Inputs.comparison (h : D.Inputs Y) (hc : D.Checked) (i j k : I) (a : i < j) (b : j < k) :
    D.c/2^49 + rootMixed (D.corrected Y) i j k ≤
      shares (D.allocated Y) i j k + D.bonus Y i j k := by
  have c := (a.trans b).ne
  have hd := hc _ _ _ (allowed h.adm h.cap a.ne) (allowed h.adm h.cap c)
    (allowed h.adm h.cap b.ne) (Bern.gram_det h.adm i j k)
  have hm := h.mixed_bound a.ne c b.ne
  unfold slack at hd
  rw [shares,allocated,allocated,allocated,bonus]
  linarith only [hm,hd]

theorem aggregate (h : D.Inputs Y) (hc : D.Checked) (hs : stationary Y) :
    1140*(D.c/2^49) - 20*D.mass ≤ energy Y + triples (D.bonus Y) := by
  have z := account (Y:=Y) (D.allocated Y) (rootMixed (D.corrected Y)) (fun _ _ _=>D.c/2^49)
    (D.bonus Y) (rootPair (D.corrected Y)) (D.price Y) (fun _ _=>0) (fun _ _=>0)
    (rootConst (D.corrected Y)) (20*D.mass) (corrected_pos h.adm hs (D.columns Y) (D.weights Y))
    (D.trace_pos Y h.adm) h.pair (h.comparison hc)
  have ces (r : ℝ) : triples (fun _ _ _ => r) = 1140*r := by
    have cnt : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℕ) else 0)=1140 := by decide +kernel
    have ct : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℝ) else 0)=1140 := by exact_mod_cast cnt
    rw [←ct]
    simp only [triples,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  simpa only [D.zero Y,ces,show pairs (fun _ _ => 0) = 0 by simp [pairs],sub_zero,add_zero] using z
#print axioms aggregate
end
end T20.Counts.Data
