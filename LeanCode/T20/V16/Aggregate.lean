import T20.V16.KernelCharge
namespace T20.V16.Data
open T20.Inner Rank
noncomputable section
variable {D : Data} {Y : Config} {F : CaseGeometry.Faceted Y} {i j k : I}
theorem Inputs.mixed_bound (h : D.Inputs Y F) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    rootMixed (D.corrected Y F) i j k ≤ D.mixed (tag Y F i j) (tag Y F i k) (tag Y F j k) :=
  have h₁ := h.corner a b
  have h₂ := h.corner b a
  have h₃ := h.corner a.symm c
  have h₄ := h.corner c a.symm
  have h₅ := h.corner b.symm c.symm
  have h₆ := h.corner c.symm b.symm
  by
    simp only [tag_swap Y F j i,tag_swap Y F k i,tag_swap Y F k j] at h₂ h₃ h₄ h₅ h₆
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆


def LocalBounds (D : Data) (Y : Config) (F : CaseGeometry.Faceted Y) (cost : Triple) :=
  ∀ i j k : I, i<j → j<k → cost i j k ≤ D.slack (tag Y F i j) (tag Y F i k) (tag Y F j k)

variable {cost : Triple}
theorem Inputs.comparison (h : D.Inputs Y F) (hc : LocalBounds D Y F cost) (i j k : I) (a : i < j) (b : j < k) :
    (D.c/2^49 + cost i j k) + rootMixed (D.corrected Y F) i j k ≤
      shares (D.allocated Y F) i j k + D.bonus Y F i j k := by
  have c := (a.trans b).ne
  have hd := hc i j k a b
  have hm := h.mixed_bound a.ne c b.ne
  unfold slack at hd
  rw [shares,allocated,allocated,allocated,bonus]
  linarith only [hm,hd]

theorem aggregate (h : D.Inputs Y F) (hc : LocalBounds D Y F cost) (hs : stationary Y) :
    1140*(D.c/2^49) + triples cost - 20*D.mass ≤ energy Y + triples (D.bonus Y F) := by
  have z := account (Y:=Y) (D.allocated Y F) (rootMixed (D.corrected Y F)) (fun i j k=>D.c/2^49 + cost i j k)
    (D.bonus Y F) (rootPair (D.corrected Y F)) (D.price Y) (fun _ _=>0) (fun _ _=>0)
    (rootConst (D.corrected Y F)) (20*D.mass) (corrected_pos h.adm hs (D.columns Y F) (D.weights Y F))
    (D.trace_pos Y h.adm) h.pair (h.comparison hc)
  have ces (r : ℝ) : triples (fun _ _ _ => r) = 1140*r := by
    have cnt : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℕ) else 0)=1140 := by decide +kernel
    have ct : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℝ) else 0)=1140 := by exact_mod_cast cnt
    rw [←ct]
    simp only [triples,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  simpa only [D.zero Y F,triples_add,ces,show pairs (fun _ _ => 0) = 0 by simp [pairs],sub_zero,add_zero] using z
#print axioms aggregate
end
end T20.V16.Data
