import T20.Gap.PSD
import T20.GeometryValTotals
import T20.GeometryOuterCrossModel
import T20.V16.Resum
import T20.SepBernGram
noncomputable section
namespace T20.Gap
open Finset CAP.Wsos Rank.Zonal Matrix T20.Inner

abbrev Mode := Fin 16
def block (w : Witness) (k : Mode) : Block :=
  w.blocks.getD k.val ⟨⟨0,0,0,0,0,0,0⟩,0,0⟩

def arg (x : ℝ) := (1000*x+111)/889
def multiplier (w : Witness) (x : ℝ) :=
  ∑ i : Fin 13, (((w.force.getD i.val 0 : ℤ) : ℝ)/2^52) * tV (arg x) i.val

def zonal (w : Witness) (x : ℝ) :=
  ∑ k : Mode, weight w k.val * (Rank.Zonal.leg ⟨k.val,by omega⟩).val x

abbrev Vec (b : Block) := Fin b.par.n → ℝ
def basis (b : Block) (k : Mode) (x : ℝ) : Vec b :=
  fun i => if i.val < b.par.n-(if k.val=0 then 1 else 2) then tV (arg x) i.val else 0
def pairing (b : Block) (f g : Vec b) : ℝ := f ⬝ᵥ b.matrix *ᵥ g

def root (w : Witness) (x y z : ℝ) :=
  ∑ k : Mode, let b := block w k
              Q k.val x y z * pairing b (basis b k x) (basis b k y)


def f (x : ℝ) := (Real.sqrt (2-2*x))⁻¹

def mass (w : Witness) := ∑ k : Mode, weight w k.val

def term (w : Witness) (x y z : ℝ) :=
  root w x y z + multiplier w x * (f y ^ 3 * (z-x*y))

def pair (w : Witness) (x : ℝ) :=
  f x - (term w x x 1 + term w x x 1) - 2*zonal w x

def slack (w : Witness) (x y z : ℝ) :=
  pair w x / 18 + pair w y / 18 + pair w z / 18 -
  (term w x y z + term w y x z + term w x z y + term w z x y +
   term w y z x + term w z y x) - (bound w + τ w + 20 * mass w / 1140)

end T20.Gap
