import T20.CensusCutHist
namespace T20.PackedCensus.Abstract
open T20.Hull20 CAP.Enum
noncomputable section

def emptyTest (n h d : Nat) :=
  Census.takeDeg (h-Census.degUnit d) 4 n fun x a =>
    Census.takeDeg a 4 n fun y _ =>
      allBelow (fun m => if 0 < m ∧ m+3 ≤ d then !Census.histAllowed (n+1) (proposal h d x y m) else true) d

theorem disallowed {n h d : Nat} (empty : emptyTest n h d=true) : ¬Possible n h d := by
  rintro ⟨x,y,m,xb,xn,yb,yn,mp,md,xp,yp,allowed⟩
  have a := Census.takeDeg_at empty xn xb xp
  have b := Census.takeDeg_at a yn yb yp
  have c := (allBelow_iff _ _).mp b m (by omega)
  simp [mp,md,allowed] at c

end
end T20.PackedCensus.Abstract
