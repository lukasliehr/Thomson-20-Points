import T20.GapOrdinary.FinalOrder
import T20.BernsteinSorted
import T20.Gap.UnitCheck

namespace T20.GapOrdinary.Boxes
open CAP.Bernstein Bern Bern.Sorted
noncomputable section

def inRange (b : Bin) : Prop := 444000 * b.den ^ 2 ≤
    (666 * b.den + 1334 * max b.u b.v)^2

theorem bound {b : Bin} {x u v : ℝ} (hx : OnArc x) (hb : b.At x u v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : inRange b := by
  have lower : 444000 ≤ (666 + 1334*x)^2 := by
    have h := hx.2
    nlinarith only [show 1 - ((666 + 1334*x)/1000)^2/2 ≤ (0.778:ℝ) from h]
  have upper := (Bin.range hb hu hv).2
  exact
    have row : (666 + 1334*x) * b.den ≤ 666 * (b.den:ℝ) + 1334 * (max b.u b.v:ℕ) := by
      linarith only [upper]
    have h0 : 0 ≤ (666 + 1334*x) * b.den :=
      mul_nonneg (by linarith [hx.1.1]) (Nat.cast_nonneg _)
    have square := pow_le_pow_left₀ h0 row 2
    have h1 := mul_le_mul_of_nonneg_right lower (sq_nonneg (b.den:ℝ))
    have a : (444000:ℝ) * (b.den:ℝ)^2 ≤
        (666 * (b.den:ℝ) + 1334 * (max b.u b.v:ℕ))^2 := by
      simpa only [mul_pow] using h1.trans (by simpa only [mul_pow] using square)
    by exact_mod_cast a

def allowed (R : Region) : Prop := possible R ∧ inRange (R 0) ∧ inRange (R 1) ∧ inRange (R 2)

instance (b) : Decidable (inRange b) := by unfold inRange; infer_instance
instance (R) : Decidable (allowed R) := by unfold allowed possible Bin.before; infer_instance

def Guarded (R : Region) (u v : ℕ → ℝ) : Prop :=
  ∃ x : ℕ → ℝ, x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ (∀ i, OnArc (x i)) ∧
    ∀ i, (R i).At (x i) (u i) (v i)

theorem feasible {R u v} (h : Guarded R u v) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i) : allowed R :=
  let ⟨x,xy,yz,arc,box⟩ := h
  have line (i : ℕ) := bound (arc i) (box i) (hu i) (hv i)
  ⟨Guard.possible ⟨x,xy,yz,box⟩ hu hv, line 0, line 1, line 2⟩

def SafeAt (P : Params) (R : Region) (X Y : ℕ) : Prop :=
  ∀ u v : ℕ → ℝ, (∀ i,0≤u i) → (∀ i,0≤v i) → Guarded R u v →
    Bad P X u v true → Bad P Y u v false → False

theorem empty {P R X Y} (impossible : ¬ allowed R) : SafeAt P R X Y :=
  fun _ _ hu hv h _ _ => impossible (feasible h hu hv)

theorem keep {P R X Y} (full : Safe P X Y) : SafeAt P R X Y :=
  fun _ _ hu hv _ a b => full _ _ hu hv a b

theorem join {P R X Y} (hp : Pre P) (a : ℕ)
    (l : SafeAt P (step R a 0) (child P a 0 X) (child P a 0 Y))
    (r : SafeAt P (step R a 1) (child P a 1 X) (child P a 1 Y)) : SafeAt P R X Y := by
  intro u v hu hv g hx hy
  obtain ⟨x,xy,yz,arc,b⟩ := g
  have fx := descend P hp a X hu hv hx
  have fy := descend P hp a Y hu hv hy
  by_cases h : u (min a 2) ≤ v (min a 2)
  · rw [if_pos h] at fx fy
    refine l _ _ hu fx.1 ⟨x,xy,yz,arc,?_⟩ fx.2 fy.2
    intro i
    by_cases e : i=min a 2
    · subst i
      simpa only [step,ite_true,updR_self] using Bin.go_left (b (min a 2))
    · simpa only [step,if_neg e,updR_ne _ _ _ _ e] using b i
  · rw [if_neg h] at fx fy
    refine r _ _ fx.1 fx.2.1 ⟨x,xy,yz,arc,?_⟩ fx.2.2 fy.2.2
    intro i
    by_cases e : i=min a 2
    · subst i
      simpa only [step,ite_true,if_neg (by decide : ¬(1:ℕ)=0),updR_self] using Bin.go_right (b (min a 2))
    · simpa only [step,if_neg e,updR_ne _ _ _ _ e] using b i


end
end T20.GapOrdinary.Boxes
