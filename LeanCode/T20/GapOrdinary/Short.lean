import T20.GapOrdinary.Radial
noncomputable section
namespace T20.GapOrdinary.Radial
open T20.Crossing (R)
open T20.Crossing.Code (horner horner_val)
open Gap

/-- Omit multiplication of the variable by the final zero tail.
This matters because the syntactic degree of a product adds the degrees. -/
def shortHorner (u : R) : List ℤ → R
  | [] => R.nat 0
  | [a] => R.int a
  | a::b::xs => R.int a + u * shortHorner u (b::xs)

theorem short_eq (u : R) (x y z : ℝ) (v : List ℤ) :
    (shortHorner u v).val x y z = (horner u v).val x y z := by
  induction v with
  | nil => rfl
  | cons a v ih => cases v with
    | nil => simp [shortHorner, horner]
    | cons b l => simp only [shortHorner, horner, R.val_add, R.val_mul, ih]

def Table.small (c : Table) (u : R) := (shortHorner u c.num).divide c.den

theorem Table.small_eq (c : Table) (u : R) (x y z : ℝ) :
    (c.small u).val x y z = (c.eval u).val x y z := by
  rw [Table.small, Table.eval, R.val_div _ _ c.pos, R.val_div _ _ c.pos, short_eq]

end T20.GapOrdinary.Radial
