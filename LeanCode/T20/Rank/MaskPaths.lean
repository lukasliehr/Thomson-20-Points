import T20.Rank.MaskJoin
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile

def allPositive (r : R) := ∀ a : Fin 20, 0 ≤ matrixWord r (500+a.val)

def walked (r : R) (page : Fin 36 → Tape) :=
  ∀ f, pass r f ((page f).lookup (lineDepth r)) = true

structure Traversed (r : R) (page : Fin 36 → Tape) : Prop where
  signs : allPositive r
  paths : walked r page

theorem Traversed.sign {r page} (h : Traversed r page) (f : Fin 36) : Positive r f :=
  fun a => h.signs (tip r f a)

theorem Traversed.to_checked {r page} (h : Traversed r page) (f : Fin 36)
    {D : FaceBinning.Level → Layer}
    (paid : ∀ j < (page f).size, let w := (page f).pointer j; Paid D r f (page f) w.stage w.pos w.start) :
    Checked D r f (page f) := ⟨h.sign f,h.paths f,paid⟩

#print axioms Traversed.to_checked
end
end T20.Rank.Traverse
