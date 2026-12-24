import T20.GapOrdinary.Ascent

noncomputable section
namespace T20.GapOrdinary.Ascent
open CAP CAP.Bernstein Bern Gap.Unit

def finalTest (P : Params) (r : Compression) (neg pos x : ℕ) :=
  below P pos &&
    dominates P r (Nat.add pos (Nat.sub (Nat.mul P.A (binomJ P)) neg)) x

theorem checked {P : Params} {r : Compression} {neg data pos x : ℕ}
    (std : Standard P) (fits : fitsRoot P = true) (ok : dataOk P data = true)
    (eq : asc3 P (Gap.Unit.bias P) = neg) (hi : below P neg = true)
    (calcPos : asc3 P data = pos) (tested : finalTest P r neg pos x = true) :
    rootOk P data = true ∧ dominates P r (rootX P data) x = true :=
  Gap.Unit.checked std fits ok eq hi (by simpa only [transfer, finalTest, calcPos] using tested)

#print axioms checked
end T20.GapOrdinary.Ascent
