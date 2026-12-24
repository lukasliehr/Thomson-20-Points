import T20.SepBernBox
import T20.SepRootedSums
import T20.SepZonalTrace
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Bern
open CAP.Bernstein
def SphereValid (P : Params) (X : ℕ) (a b c : Span) : Prop :=
  ∀ u v w : V, ‖u‖=1 → ‖v‖=1 → ‖w‖=1 → a.contains ⟪u,v⟫ → b.contains ⟪u,w⟫ → c.contains ⟪v,w⟫ →
    0≤pEval P X (a.coord ⟪u,v⟫) (b.coord ⟪u,w⟫) (c.coord ⟪v,w⟫)
theorem Sign.on_sphere {P : Params} {X Y d : ℕ} {a b c : Span} (hs : Sign P X Y) (hc : ConeOK P Y d a b c) :
    SphereValid P X a b c :=
  fun u v w hu hv hw h₁ h₂ h₃ =>
    let ⟨hd,wa,wb,wc,h⟩ := hc
    let ⟨hx,ex⟩ := Span.param wa h₁
    let ⟨hy,ey⟩ := Span.param wb h₂
    let ⟨hz,ez⟩ := Span.param wc h₃
    hs _ _ _ hx hy hz (negDet_le hd h (by rw [ex,ey,ez];exact sphere_det hu hv hw))
end T20.Bern
namespace T20.Dummy
abbrev I := Fin 21
abbrev RealLabel := Fin 20
abbrev Family := I→V
def extend (Y : Config) (n : V) : Family := Fin.cons n Y
theorem unit_extend {Y : Config} (ha : admissible Y) {n : V} (hn : ‖n‖=1) :
    ∀ i,‖extend Y n i‖=1 := Fin.cases hn ha.2
def gram (X : Family) (i j : I) := inner ℝ (X i) (X j)
def pairEnergy (X : Family) (i j : I) := if i=0 ∨ j=0 then 0 else ‖X i-X j‖⁻¹
def energy (X : Family) := ∑ i,∑ j,if i<j then pairEnergy X i j else 0
theorem energy_extend (Y : Config) (n : V) : energy (extend Y n)=T20.energy Y := by
  simp only [energy,T20.energy,Fin.sum_univ_succ (f:=fun i => ∑ j : I,if i<j then pairEnergy (extend Y n) i j else 0)]
  simp only [pairEnergy,Fin.sum_univ_succ (f:=fun j : I => if (0:I)<j then _ else _),
    ite_true,true_or,ite_self,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp [extend,Fin.succ_lt_succ_iff]
end T20.Dummy
