import T20.Gap.UnitCheck
open CAP CAP.Bernstein
namespace T20.Gap.Unit
noncomputable section

/-- Ascending a constant coefficient array gives the first n+1 entries of
Pascal row n+1 in each coordinate. This formula is checked against asc3. -/
def bin (n vs : ℕ) :=
  Nat.sub (Nat.pow (Nat.add 1 (Nat.shiftLeft 1 vs)) (n+1)) (Nat.shiftLeft 1 (vs*(n+1)))

def baseline (P : Params) :=
  Nat.shiftLeft (Nat.mul (Nat.mul (bin P.n (vs1 P)) (bin P.n (vs2 P)))
    (bin P.n (vs3 P))) (Nat.sub P.aH 1)
end
end T20.Gap.Unit
