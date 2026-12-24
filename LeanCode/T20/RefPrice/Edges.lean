import T20.RefPrice.TripleProof
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)

def linkedTo (q : Task) (i j : Label) : Prop :=
  let b := (domain q)[orbit i j]!
  (34201:ℚ)/125000 ≤ b.1 ∧ b.2 ≤ 778/1000

def enabled (q : Task) (e : Edge) : Prop :=
  let a := sourcePerm
  e.i < e.j ∧ e.k ≠ e.l ∧ triangle mask0 (a e.i) (a e.j) (a e.k) ∧
    triangle mask0 (a e.i) (a e.j) (a e.l) ∧ linkedTo q e.i e.k ∧ linkedTo q e.j e.k ∧
    linkedTo q e.i e.l ∧ linkedTo q e.j e.l

theorem ordered (i j : Label) : orbit i j = orbit j i := by revert i j; decide +kernel

theorem side_range {q : Task} {Y : Config} (box : InBox (domain q) Y)
    {i j : Label} (ne : i≠j) (test : linkedTo q i j) :
    34201 / 125000 ≤ product Y i j ∧ product Y i j ≤ 0.778 := by
  have pos : product Y i j ∈ Set.Icc (((domain q)[orbit i j]!.1):ℝ)
      (((domain q)[orbit i j]!.2):ℝ) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact box _ _ h
    · rw [ordered i j,show product Y i j=product Y j i from real_inner_comm ..]
      exact box _ _ h
  have l := (Rat.cast_le (K:=ℝ)).mpr test.1
  have u := (Rat.cast_le (K:=ℝ)).mpr test.2
  constructor
  · exact (show (34201:ℝ)/125000 ≤ ((34201/125000:ℚ):ℝ) by norm_num).trans (l.trans pos.1)
  · exact (pos.2.trans u).trans (by norm_num)

def gain (W : Certificate) (Y : Config) (e : Edge) (s : Bool) :=
  e.weight (W.argument Y (label e.i e.j)) *
    TwoFace.phi (1/3) (1/16) (product Y e.i e.j) (product Y e.i (e.vertex s))
      (product Y e.j (e.vertex s))

theorem side_bound {q : Task} {Y : Config} {e : Edge} (ok : enabled q e) (W : Certificate)
    (hy : admissible Y) (hull : Hull mask0 Y) (box : InBox (domain q) (relabel Y)) :
    0 ≤ gain W (relabel Y) e false + gain W (relabel Y) e true := by
  obtain ⟨ij,ne,ak,al,ik,jk,il,jl⟩ := ok
  have a := side_range box (fun h => ak.2.2.1 (congrArg sourcePerm h.symm)) ik
  have b := side_range box (fun h => ak.2.1 (congrArg sourcePerm h)) jk
  have c := side_range box (fun h => al.2.2.1 (congrArg sourcePerm h.symm)) il
  have d := side_range box (fun h => al.2.1 (congrArg sourcePerm h)) jl
  rw [gain,gain,←mul_add]
  exact TwoFace.weighted_pair (dot_le (relabel_ok hy) _ _)
    (sum_nonneg fun _ _ => sq_nonneg _)
    (hull.opposite _ _ _ _ (sourcePerm.injective.ne ne) ak al)
    (TwoFace.base _ _ _ a.1 a.2 b.1 b.2) (TwoFace.base _ _ _ c.1 c.2 d.1 d.2)

#print axioms side_bound
end
end T20.ReferenceStage.Price
