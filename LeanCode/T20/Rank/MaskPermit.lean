import T20.Rank.MaskJoin
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile Shares
/-- The registered positions are the original ordered cells of the top grid. -/
def address (p : Position) (j : Lane) : Index :=
  fun a => Fin.ofNat 128 (cubeIndex p j a)

theorem addr_here (i : Index) : address (here 4 i) (slot 4 i) = i := by
  funext a
  rw [address,high_bin]
  exact Fin.ext (Nat.mod_eq_of_lt (i a).isLt)

structure Permit where
  reach : Nat
  barred : Nat
  grant : K → Nat
  requests : Nat

def Permit.row (u : Permit) (j : Lane) := CAP.slot 16 u.requests j.val

def markCheck (u : Permit) (j : Lane) (i : Index) : Bool :=
  !u.reach.testBit j.val ||
    ((RankAngles.cellFlags (i 0)).testBit (8*((i 1).val*128+(i 2).val)) &&
      (!u.barred.testBit j.val || decide (errors i 0 < 0)) &&
      (let m := u.row j
       FaceEnum.all (fun k : K => !((u.grant k).testBit j.val) || m.testBit k.val) &&
        (m == 0 || (contained m (physical128.cellUse i) &&
          FaceEnum.all (fun c => contained m (physical128.nodeUse i c))))))

def verified (p : Position) (u : Permit) :=
  FaceEnum.all fun j => markCheck u j (address p j)

structure Valid (p : Position) (u : Permit) : Prop where
  reached : ∀ j : Lane, u.reach.testBit j.val = true →
    let i := address p j
    RankAngles.Reached (i 0) (i 1) (i 2)
  barred : ∀ j : Lane, u.reach.testBit j.val = true → u.barred.testBit j.val = true →
    errors (address p j) 0 < 0
  grant : ∀ j : Lane, u.reach.testBit j.val = true → ∀ k : K,
    (u.grant k).testBit j.val = true → physical128.Selected (address p j) k

theorem verified_ok {p : Position} {u : Permit} (h : verified p u = true) : Valid p u := by
  have atCell := (FaceEnum.all_spec _).mp h
  simp only [markCheck,Bool.or_eq_true_iff,Bool.not_eq_true',Bool.and_eq_true,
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
    exact ⟨contained_bit w.1 bit,fun c => contained_bit (w.2 c) bit⟩

#print axioms verified_ok
end
end T20.Rank.Traverse
