import T20.Model
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
namespace T20.TerminalRooted
open Finset Complex
open scoped BigOperators ComplexConjugate RealInnerProductSpace
noncomputable section

/-- The circle kernel recurrence in the physical pair products. -/
def circle (u v w : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => w-u*v
  | n+2 => 2*(w-u*v)*circle u v w (n+1) - (1-u^2)*(1-v^2)*circle u v w n

theorem circle_power (z : ℂ) (u v w : ℝ) (hRe : z.re=w-u*v)
    (hN : normSq z=(1-u^2)*(1-v^2)) (k : Nat) : circle u v w k = (z^k).re := by
  have recurrence (n : ℕ) : z^(n+2) = ((2*z.re:ℝ):ℂ)*z^(n+1) - ((normSq z:ℝ):ℂ)*z^n := by
    rw [← add_conj,← mul_conj]; ring
  induction k using Nat.twoStepInduction with
  | zero => simp [circle]
  | one => simpa [circle] using hRe.symm
  | more n h₀ h₁ => rw [circle,h₀,h₁,recurrence n]; simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hRe,hN]

/-- Plane coordinates at a unit root realize every labelled interaction via one complex power. -/
theorem coordinates (r : V) (hr : ‖r‖=1) :
    ∃ z : V → ℂ, ∀ a b : V, ‖a‖=1 → ‖b‖=1 → ∀ k : Nat,
      circle (inner ℝ r a) (inner ℝ r b) (inner ℝ a b) k = (z a ^ k * conj (z b ^ k)).re := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => r) :=
    ⟨fun _ => hr,fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 := hb 0 (Set.mem_singleton 0)
  let z (a : V) : ℂ := ⟨inner ℝ (b 1) a,inner ℝ (b 2) a⟩
  have dot (a c : V) : (z a * conj (z c)).re = inner ℝ a c - inner ℝ r a*inner ℝ r c := by
    have h := b.sum_inner_mul_inner a c
    rw [Fin.sum_univ_three,b0] at h
    have e0 : inner ℝ a r = inner ℝ r a := real_inner_comm _ _
    have e1 : inner ℝ a (b 1) = inner ℝ (b 1) a := real_inner_comm _ _
    have e2 : inner ℝ a (b 2) = inner ℝ (b 2) a := real_inner_comm _ _
    rw [e0,e1,e2] at h
    simp [z,Complex.mul_re]; linarith only [h]
  have sq (a : V) (ha : ‖a‖=1) : normSq (z a) = 1-(inner ℝ r a)^2 := by
    have h := dot a a
    rw [mul_conj,Complex.ofReal_re,real_inner_self_eq_norm_sq,ha] at h
    simpa [pow_two] using h
  refine ⟨z,fun a c ha hc k => ?_⟩
  have N : normSq (z a * conj (z c)) = _ := (normSq_mul ..).trans (by rw [normSq_conj,sq a ha,sq c hc])
  simpa [mul_pow,map_pow] using circle_power _ _ _ _ (dot a c) N k

/-- An arbitrary labelled column of rooted features, with an arbitrary real root offset. -/
theorem column_nonneg {ι : Type*} (s : Finset ι) (z : ι → ℂ) (v : ι → ℝ) (k : Nat) (c : ℝ) :
    0 ≤ c^2 + 2*c*(∑ i ∈ s, v i*(z i^k).re) +
      ∑ i ∈ s, ∑ j ∈ s, (v i*v j)*(z i^k * conj (z j^k)).re := by
  let A := fun i => v i*(z i^k).re
  let B := fun i => v i*(z i^k).im
  have entry (i j : ι) : (v i*v j)*(z i^k * conj (z j^k)).re = A i*A j+B i*B j := by
    simp only [A,B,Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  simp_rw [entry]
  simp only [sum_add_distrib,← sum_mul_sum]
  change 0 ≤ c^2 + 2*c*(∑ i ∈ s,A i) + ((∑ i ∈ s,A i)*(∑ i ∈ s,A i) + (∑ i ∈ s,B i)*(∑ i ∈ s,B i))
  nlinarith only [sq_nonneg (c+∑ i ∈ s,A i),sq_nonneg (∑ i ∈ s,B i)]
theorem physical_column {ι : Type*} (s : Finset ι) (r : V) (hr : ‖r‖=1) (Y : ι → V)
    (hy : ∀ i, ‖Y i‖=1) (v : ι → ℝ) (k : Nat) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, (v i * v j) * circle (inner ℝ r (Y i)) (inner ℝ r (Y j))
      (inner ℝ (Y i) (Y j)) k := by
  obtain ⟨z,hz⟩ := coordinates r hr
  simp_rw [hz _ _ (hy _) (hy _) k]
  simpa using column_nonneg s (z ∘ Y) v k 0

#print axioms physical_column
end
end T20.TerminalRooted
