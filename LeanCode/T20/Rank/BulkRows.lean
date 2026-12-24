import T20.Rank.FieldBounds
namespace T20.Rank.Bulk
open Dihedral128
noncomputable section

def window (w n j : ℕ) := trim (w >>> (32*n*j)) (32*n)
def Linked {m : ℕ} (row : Fin m → ℕ) (w n : ℕ) : Prop :=
  ∀ j, trim (row j) (32*n) = window w n j.val

end
end T20.Rank.Bulk
