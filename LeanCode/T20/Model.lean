import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

open scoped BigOperators Classical

namespace T20

abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable def turn := fun (j : Fin 3) (x y z : ℝ) =>
      let c : ℝ := if j = 0 then 1 else -1 / 2
      let s : ℝ := if j = 0 then 0 else if j = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2
      (!₂[c*x - s*y, s*x + c*y, z] : EuclideanSpace ℝ (Fin 3))

noncomputable def conf := fun (p : Fin 3 → ℝ) =>
      let a := p 0
      let b := p 1
      let c := p 2
      let r := fun z : ℝ => Real.sqrt (1 - z^2)
      let upper := fun j z => turn j (r z / 2) (Real.sqrt 3 * r z / 2) z
      let lower := fun j z => turn j (r z) 0 z
      let equator := fun j e => turn j c (e * r c) 0
      (![lower 0 (-b), equator 2 (-1),
        upper 0 a, lower 2 b,
        !₂[0, 0, 1], upper 2 (-a),
        equator 0 (-1), upper 2 a,
        lower 2 (-b), lower 0 b,
        upper 1 a, lower 1 b,
        equator 2 1, !₂[0, 0, -1],
        upper 1 (-a), equator 0 1,
        equator 1 1, equator 1 (-1),
        lower 1 (-b), upper 0 (-a)] : Fin 20 → V)

noncomputable def energy := fun X : Fin 20 → V =>
      ∑ i : Fin 20, ∑ j : Fin 20, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

noncomputable def admissible := fun X : Fin 20 → V =>
      Function.Injective X ∧ ∀ i, ‖X i‖ = 1

noncomputable def critical := fun p : Fin 3 → ℝ =>
      p 0 ∈ Set.Icc (693 / 1000 : ℝ) (694 / 1000) ∧
      p 1 ∈ Set.Icc (542 / 1000 : ℝ) (543 / 1000) ∧
      p 2 ∈ Set.Icc (819 / 1000 : ℝ) (820 / 1000) ∧
      HasFDerivAt (𝕜 := ℝ) (fun q => energy (conf q)) 0 p

noncomputable def e₀ : ℝ := 1508815683337565033884013977201939530942796706073823694265339459040518099651010769682492552224304702352 / 10^100

def Congruent (Y X : Fin 20 → V) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 20)), ∀ i, Y i = R (X (σ i))

def Conclusion : Prop :=
  ∃ p, critical p ∧ (∀ q, critical q → q = p) ∧
      (let X := conf p
       let sym := fun R : V ≃ₗᵢ[ℝ] V => Set.range (R ∘ X) = Set.range X
       admissible X ∧ e₀ < energy X ∧ energy X < e₀ + 1 / 10^100 ∧
       (∀ Y : Fin 20 → V, admissible Y →
         energy X ≤ energy Y ∧
         (energy Y = energy X ↔
           ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 20)), ∀ i, Y i = R (X (σ i)))) ∧
       Nat.card { R // sym R } = 12 ∧
       (∀ R : V ≃ₗᵢ[ℝ] V, sym R ↔
         ∃ (j : Fin 3) (s t : ℝ), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
           ∀ v : V, R v = turn j (v 0) (s * v 1) (t * v 2)))

end T20
