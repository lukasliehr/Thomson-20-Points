import T20.Rank.MaskPermit
import T20.Rank.MaskBase
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Bulk Shares FaceWide

theorem panel_error {p : Position} (h : LowPos 4 p) (j : Lane) :
    readE high p j 0 = errors (address p j) 0 := by
  have size (a : Axis) : (address p j a).val = cubeIndex p j a := by
    change cubeIndex p j a % 128 = _
    apply Nat.mod_eq_of_lt
    obtain ⟨x,y,z⟩ := h
    simp only [cubeIndex]
    split_ifs <;> omega
  rw [readE,errors,FineCells.field,fine_signed,size,size]
  rfl

def topChecks (r : R) (f : Fin 36) (t : Tape) (a : Nat) (p : Position)
    (u : Permit) (B : Kernel.Table) :=
  decide (LowPos 4 p) && contained (t.mark a) u.reach && contained (t.inactive a) u.barred &&
    FaceEnum.all (fun k : K => entry r f k == 0 ||
      contained (masks (t.groups a)) (u.grant k)) &&
    (t.length a == 0 || replay r f 4 p B (t.groups a))

theorem approved_top {r f t a p u B} (src : Backed high p B) (flags : Valid p u)
    (pass : topChecks r f t a p u B = true) :
    Paid low r f t 4 p a := by
  simp only [topChecks,Bool.and_eq_true,decide_eq_true_eq,FaceEnum.all_spec,
    Bool.or_eq_true_iff,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨inside,allReach⟩,allIdle⟩,permitted⟩,doneRun⟩ := pass
  have banned (j : Lane) (h : (t.inactive a).testBit j.val=true) : readE high p j 0 < 0 := by
    rw [panel_error inside]
    refine flags.barred j (contained_bit allReach ?_) (contained_bit allIdle h)
    simp [Tape.mark,Nat.testBit_or,h]
  constructor
  · exact banned
  · intro nonempty
    exact of_replay src (doneRun.resolve_left (by intro z; simp [Tape.groups,z] at nonempty))
  · intro _ i pos selected
    have reach := contained_bit allReach selected
    have q : address p (slot 4 i) = i := by rw [pos,addr_here]
    have e := flags.reached (slot 4 i) reach
    dsimp only at e
    rw [q] at e
    refine ⟨e,?_⟩
    intro live k nz
    rw [Tape.mark,Nat.testBit_or,Bool.or_eq_true_iff] at selected
    have active := selected.resolve_left (by
      intro idle
      have d := banned _ idle
      rw [pos,fine_error] at d
      exact d.not_ge live)
    have seen := flags.grant _ reach k (contained_bit ((permitted k).resolve_left nz) active)
    rwa [q] at seen

#print axioms approved_top
end
end T20.Rank.Traverse
