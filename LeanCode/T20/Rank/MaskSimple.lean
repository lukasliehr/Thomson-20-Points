import T20.Rank.FlagSound
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Bulk Shares
def atCell (u : Permit) (j : Lane) (i : Index) : Bool :=
  !u.reach.testBit j.val ||
    ((RankAngles.cellFlags (i 0)).testBit (8*((i 1).val*128+(i 2).val)) &&
      (!u.barred.testBit j.val || decide (errors i 0 < 0)) &&
      (let m := u.row j
       FaceEnum.all (fun k : K => !((u.grant k).testBit j.val) || m.testBit k.val) &&
        (m == 0 || contained m (physical128.cellUse i))))

def simplePermit (p : Position) (u : Permit) :=
  FaceEnum.all fun j => atCell u j (address p j)

theorem simple_ok (hc : NodeCoverage) {p : Position} {u : Permit} (h : simplePermit p u = true) : Valid p u := by
  have atCell := (FaceEnum.all_spec _).mp h
  simp only [Traverse.atCell,Bool.or_eq_true_iff,Bool.not_eq_true',Bool.and_eq_true,
    decide_eq_true_eq,FaceEnum.all_spec,beq_iff_eq] at atCell
  constructor
  · intro j hit
    exact ((atCell j).resolve_left (by simp [hit])).1.1
  · intro j hit off
    exact (((atCell j).resolve_left (by simp [hit])).1.2).resolve_left (by simp [off])
  · intro j hit k enabled
    have q := ((atCell j).resolve_left (by simp [hit])).2
    have bit := (q.1 k).resolve_left (by simp [enabled])
    have w := q.2.resolve_left (by intro zero; simp [zero] at bit)
    exact marked_nodes hc _ _ (contained_bit w bit)

#print axioms simple_ok
end
end T20.Rank.Traverse
