import T20.SepRootedForces

open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Separation

theorem tangent_diag (z : ℝ) (k : ℕ) : tangentPower z z 1 k = (1-z^2)^k := by
  unfold tangentPower
  induction k using Nat.twoStepInduction with
  | zero => simp [tangentPower,TerminalRooted.circle]
  | one => simp [tangentPower,TerminalRooted.circle,sq]
  | more k h₀ h₁ =>
    rw [TerminalRooted.circle,h₀,h₁,pow_succ,pow_succ]
    ring

theorem tangent_symm (x y z : ℝ) (k : ℕ) : tangentPower x y z k = tangentPower y x z k := by
  unfold tangentPower
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [tangentPower,TerminalRooted.circle,mul_comm]
  | more k h₀ h₁ => rw [TerminalRooted.circle,TerminalRooted.circle,h₀,h₁]; ring

/-- The diagonal is the exact radial correction; the remaining ordered terms
have distinct endpoints. The chosen root can be an auxiliary unit vector. -/
theorem rooted_sum {Y : Config} (ha : admissible Y) (n : V) (hn : ‖n‖=1)
    (k : ℕ) (w : Label → ℝ) (s : Finset Label) :
    0 ≤ (∑ i ∈ s, w i^2*(1-⟪n,Y i⟫^2)^k) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j * tangentPower ⟪n,Y i⟫ ⟪n,Y j⟫ ⟪Y i,Y j⟫ k := by
  let t i j := w i*w j*tangentPower ⟪n,Y i⟫ ⟪n,Y j⟫ ⟪Y i,Y j⟫ k
  have h := tangent_positive n hn ha k (fun i => if i∈s then w i else 0)
  have hfull : 0≤∑ i ∈ s,∑ j ∈ s,t i j := by
    simpa [t,ite_mul,mul_ite] using h
  apply hfull.trans_eq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_erase_add (s:=s) (t i) hi,add_comm]
  congr 1
  simp [t,tangent_diag,ha.2,sq]

/-- A bank of factored positive-semidefinite matrices contributes one
nonnegative square per column after evaluating its radial features. -/
theorem rooted_bank {Y : Config} (ha : admissible Y) (n : V) (hn : ‖n‖=1)
    (k d : ℕ) (f : Fin d → Label → ℝ) (s : Finset Label) :
    0 ≤ ∑ a, ((∑ i ∈ s, f a i^2*(1-⟪n,Y i⟫^2)^k) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, f a i*f a j*tangentPower ⟪n,Y i⟫ ⟪n,Y j⟫ ⟪Y i,Y j⟫ k) :=
  sum_nonneg fun a _ => rooted_sum ha n hn k (f a) s

#print axioms rooted_bank
end T20.Separation
