import T20.Rank.MaskLow
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile FaceBinning

def smallPrice (r : R) (f : Fin 36) (t : Tape) (w : Pointer) :=
  if h : w.stage.val < 4 then
    let d : Level := ⟨w.stage.val,h⟩
    decide (LowPos d.val w.pos) &&
      (t.inactive w.start == 0 || blank t w.start d.val w.pos) &&
      (t.length w.start == 0 ||
        replay r f w.stage w.pos (table d w.pos) (t.groups w.start))
  else true

def smallRow (r : R) (f : Fin 36) (t : Tape) :=
  CAP.Enum.allBelow (fun j => smallPrice r f t (t.pointer j)) t.size

theorem small_price {r f t w} (ok : smallPrice r f t w = true) (hd : w.stage.val < 4) :
    Paid low r f t w.stage w.pos w.start := by
  let d : Level := ⟨w.stage.val,hd⟩
  simp only [smallPrice,dif_pos hd,Bool.and_eq_true,Bool.or_eq_true_iff,beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨bounds,ex⟩,paid⟩ := ok
  constructor
  · intro j h
    rw [stage,dif_pos hd]
    exact blank_sound d bounds (ex.resolve_left (by intro eq; simp [eq] at h)) j h
  · intro nonempty
    have live := paid.resolve_left (by intro z; simp [Tape.groups,z] at nonempty)
    rw [stage,dif_pos hd]
    exact of_replay (table_ok (l:=d) bounds) live
  · intro eq
    rw [eq] at hd
    exact False.elim ((show ¬ (4 : Scale).val < 4 by decide) hd)

theorem small_sound {r f t} (ok : smallRow r f t = true) {j} (hj : j < t.size)
    (hd : (t.pointer j).stage.val < 4) :
    Paid low r f t (t.pointer j).stage (t.pointer j).pos (t.pointer j).start :=
  small_price ((CAP.Enum.allBelow_iff _ _).mp ok j hj) hd

def smallSheet (r : R) (s : Fin 36 → Tape) : Prop :=
  ∀ f, smallRow r f (s f) = true

#print axioms small_sound
end
end T20.Rank.Traverse
