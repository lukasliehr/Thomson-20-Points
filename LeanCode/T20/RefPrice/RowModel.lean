import T20.RefPrice.PairProof
namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Circuit

/-- Use each checked matrix row itself as the source of the feature coefficients. -/
def locate (B : Bank) (i : Label) (k : Fin 6) (j : Label) (a : Fin 6) :=
  let n := if k=0 ∧ a=0 then B.lookup i 0 0 0 else B.lookup i k j a
  if n < (B.tab i k).inputs.size then n else 0

def indexBank (B : Bank) : Bank := ⟨B.tab,locate B⟩

def withRows (D : Matrices) (B : Bank) : Matrices :=
  {D with features := fun i k j a => (B.tab i k).inputs[locate B i k j a]!}

def Layout (B : Bank) (D : Matrices) := ∀ i : Label,
  (B.tab i 0).inputs[locate B i 0 0 0]! = D.center i ∧ ∀ k,
    (B.tab i k).n = D.cols i k ∧ 0 < (B.tab i k).inputs.size

def Centered (D : Matrices) := ∀ i j, D.features i 0 j 0 = D.center i

theorem withRows_cost (D : Matrices) (B : Bank) : (withRows D B).cost = D.cost := rfl

theorem layout_valid {B D} (h : Layout B D) :
    (indexBank B).Valid (withRows D B) := by
  intro i k
  refine ⟨((h i).2 k).1,?_⟩
  intro j a
  refine ⟨?_,rfl⟩
  change locate B i k j a < (B.tab i k).inputs.size
  unfold locate
  dsimp only
  split_ifs <;> first | assumption | exact ((h i).2 k).2

theorem layout_center {B D} (h : Layout B D) : Centered (withRows D B) := by
  intro i j
  exact (h i).1

#print axioms layout_valid
#print axioms layout_center
end
end T20.ReferenceStage.Price
