import T20.Rank.MaskWalk
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

structure Tracking (c : Cuts) where
  pos : ℕ → Position
  cell : ℕ → Lane
  oct : ℕ → Fin 8
  next : ∀ d, d < 4 → nextPos (pos d) (oct d) = pos (d+1)
  parent : ∀ d, d < 4 → parentLane (oct d) (cell (d+1)) = cell d
  live : ∀ d, d ≤ 4 → Legal c d (pos d) (cell d)

theorem walk_hit {c : Cuts} (a : Tracking c) (M : Atlas)
    (n d need : ℕ) (remaining : d+n=4)
    (pass : walk c M n d (a.pos d) need = true)
    (visit : need.testBit (a.cell d).val = true) :
    ∃ l, d ≤ l ∧ l ≤ 4 ∧ (M l (a.pos l)).ready.testBit (a.cell l).val = true := by
  induction n generalizing d need with
  | zero =>
    have eq : d = 4 := by omega
    have bit := work_bit (a.live d (by omega)) visit
    rw [show 2^(4-d)=1 by simp [eq]] at bit
    have nz : need ≠ 0 := by intro u; simp [u] at visit
    simp only [walk,Bool.or_eq_true_iff] at pass
    exact ⟨d,le_rfl,eq.le,contained_bit (pass.resolve_left (fun h => nz (beq_iff_eq.mp h))) bit⟩
  | succ k ih =>
    have lt : d < 4 := by omega
    have bit := work_bit (a.live d lt.le) visit
    rw [show 4-d=k+1 by omega] at bit
    have nz : need ≠ 0 := by intro u; simp [u] at visit
    have live : work need c (2^(k+1)) (a.pos d) ≠ 0 := by intro u; simp [u] at bit
    simp only [walk,Bool.or_eq_true_iff,beq_iff_eq,nz,live,false_or,Bool.and_eq_true] at pass
    have ok := contained_bit pass.1 bit
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at ok
    rcases ok with doneHere|lower
    · exact ⟨d,le_rfl,lt.le,doneHere⟩
    · have nonempty : (M d (a.pos d)).divide ≠ 0 := by intro z; simp [z] at lower
      have h := (FaceEnum.all_spec _).mp (pass.2.resolve_left nonempty) (a.oct d)
      rw [a.next d lt,QuickWalk.next_eq,fastChild_eq] at h
      obtain ⟨l,le,hi,q⟩ := ih (d+1) _ (by omega) h (by
        rw [childMask_bit,a.parent d lt]
        exact lower)
      exact ⟨l,by omega,hi,q⟩

#print axioms walk_hit
end
end T20.Rank.Traverse
