import T20.Five.Plane
import T20.Five.Complete
namespace T20.Five
open CaseGeometry ArcPath Finset
open scoped RealInnerProductSpace
noncomputable section
variable {Y : Config} {F : Faceted Y} {i j : Label}

private theorem include_other {a b x y p : ℝ} (hb : 0<b) (ab : a+b=1)
    (h : p ≤ a*x+b*y) (e : x=p) : p ≤ y := by
  subst x
  apply le_of_mul_le_mul_left _ hb
  linarith only [h,congrArg (·*p) ab]

theorem touch (p : Hit Y F i j) (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (ij : i≠j) (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445)
    (w : Label) (hw : w=p.left ∨ w=p.right) :
    ∃ t : ℝ, |t|≤0.24 ∧
      ⟪plane (Y i) (Y j) t,Y w⟫=level (Y i) (Y j) ∧
      level (Y i) (Y j)≤⟪plane (Y i) (Y j) t,Y p.left⟫ ∧
      level (Y i) (Y j)≤⟪plane (Y i) (Y j) t,Y p.right⟫ := by
  obtain ⟨ne,d⟩ := endpoint_pair p hy hs hu ij h w hw
  let t := (level (Y i) (Y j)-⟪mid (Y i) (Y j),Y w⟫)/⟪axis (Y i) (Y j),Y w⟫
  have e : ⟪plane (Y i) (Y j) t,Y w⟫=level (Y i) (Y j) := by
    rw [plane,inner_add_left,real_inner_smul_left,show t*_=_ from div_mul_cancel₀ _ ne,add_sub_cancel]
  refine ⟨t,?_,e,?_⟩
  · unfold t
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr ne)).mpr d
  have z := plane_hit p hy h t
  rcases hw with a|a
  · rw [a] at e
    exact ⟨e.ge,include_other p.dpos p.right_sum z e⟩
  · rw [a] at e
    exact ⟨include_other p.cpos ((add_comm ..).trans p.right_sum) (z.trans_eq (add_comm ..)) e,e.ge⟩

theorem limited (p : Hit Y F i j) (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (ij : i≠j) (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445)
    {t : ℝ} (bt : |t|≤0.24)
    (a : level (Y i) (Y j)≤⟪plane (Y i) (Y j) t,Y p.left⟫)
    (b : level (Y i) (Y j)≤⟪plane (Y i) (Y j) t,Y p.right⟫)
    {k : Label} (ik : i≠k) (jk : j≠k) (hi : level (Y i) (Y j)≤⟪plane (Y i) (Y j) t,Y k⟫) :
    k=p.left ∨ k=p.right := by
  let v := plane (Y i) (Y j) t
  obtain ⟨pos,gap⟩ := plane_height (hy.2 i) (hy.2 j) h bt
  have occ := five_cap Y hy hs hu (normRay v) (unit_ray (norm_pos_iff.mp pos))
  have member {l} (hz : level (Y i) (Y j)≤⟪v,Y l⟫) : l∈occupants Y (normRay v) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [normRay,real_inner_smul_left,←div_eq_inv_mul]
    exact (le_div_iff₀ pos).mpr (gap.le.trans hz)
  obtain ⟨u,w,_⟩ := plane_sides (hy.2 i) (hy.2 j) h t
  have sub : ({i,j,p.left,p.right}:Finset Label) ⊆ occupants Y (normRay v) :=
    insert_subset (member u.ge) (insert_subset (member w.ge) (insert_subset (member a)
      (singleton_subset_iff.mpr (member b))))
  have card : ({i,j,p.left,p.right}:Finset Label).card=4 := by
    simp [ij,p.ik,p.il,p.jk,p.jl,p.distinct]
  have eq := eq_of_subset_of_card_le sub (occ.trans_eq card.symm)
  have m := member hi
  rw [←eq] at m
  simpa only [mem_insert,mem_singleton,ik.symm,jk.symm,false_or] using m

/-- Even two nonconsecutive crossed edges would exceed the cap occupancy bound. -/
theorem unique_ends (p q : Hit Y F i j) (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (ij : i≠j) (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445) :
    (q.left=p.left ∨ q.left=p.right) ∧ (q.right=p.left ∨ q.right=p.right) := by
  have right : q.right=p.left ∨ q.right=p.right → q.left=p.left ∨ q.left=p.right := by
    intro hr
    obtain ⟨t,bt,eq,a,b⟩ := touch p hy hs hu ij h _ hr
    exact limited p hy hs hu ij h bt a b q.ik q.jk
      (include_other q.cpos ((add_comm ..).trans q.right_sum) ((plane_hit q hy h t).trans_eq (add_comm ..)) eq)
  have left : q.left=p.left ∨ q.left=p.right → q.right=p.left ∨ q.right=p.right := by
    intro hl
    obtain ⟨t,bt,eq,a,b⟩ := touch p hy hs hu ij h _ hl
    exact limited p hy hs hu ij h bt a b q.il q.jl
      (include_other q.dpos q.right_sum (plane_hit q hy h t) eq)
  obtain ⟨t,bt,_,a,b⟩ := touch p hy hs hu ij h p.left (.inl rfl)
  by_cases e : level (Y i) (Y j) ≤ ⟪plane (Y i) (Y j) t,Y q.left⟫
  · have hl := limited p hy hs hu ij h bt a b q.ik q.jk e
    exact ⟨hl,left hl⟩
  · have g := plane_hit q hy h t
    have hr := limited p hy hs hu ij h bt a b q.il q.jl (by
      apply le_of_mul_le_mul_left _ q.dpos
      linarith only [g,congrArg (· * level (Y i) (Y j)) q.right_sum,
        mul_le_mul_of_nonneg_left (le_of_not_ge e) q.cpos.le])
    exact ⟨right hr,hr⟩
#print axioms unique_ends
end
end T20.Five
