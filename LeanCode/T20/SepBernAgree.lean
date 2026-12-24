import T20.SepBernAtoms

namespace T20.Bern
open T20.Separation
open CAP CAP.Bernstein Finset

/-- Certificate for the identity k * array = sum of atoms.
Checking a single integer equality is sufficient because the digit bounds apply
on both sides. No source code of the tensor generator is trusted. -/
def agrees (P : Params) (X k : ℕ) (l : List Mono) : Bool :=
  l.all (Mono.fit (P.n+1)) &&
    Nat.blt (k * (1 <<< P.aH) + total posC l + total negC l) (1 <<< P.V) &&
    Nat.beq (k*X + packed P negC l)
      (k * ((1 <<< (P.aH-1)) * ones P.V (cube P.n)) + packed P posC l)

theorem agrees_digits (P : Params) (X k : ℕ) (l : List Mono) (h : 1 ≤ P.V ∧ dataOk P X = true)
    (ha : agrees P X k l = true) :
    ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) →
      k*slot P.V X e + addrs (P.n+1) negC l e =
        k*2^(P.aH-1) + addrs (P.n+1) posC l e :=
  let ⟨hV, hd⟩ := h
  let ⟨⟨hX,hb⟩,⟨hZ,hb'⟩⟩ := data_rep P X hV hd
  let ⟨h₀, h₁⟩ := Bool.and_eq_true_iff.mp ha
  let ⟨hf,h₂⟩ := Bool.and_eq_true_iff.mp h₀
  have he := Nat.eq_of_beq_eq_true h₁
  have lim : k*2^P.aH + total posC l + total negC l < 2^P.V :=
    by simpa only [Nat.blt_eq, Nat.one_shiftLeft] using h₂
  have lim₁ : ∀ i, i < (P.n+1)*(P.n+1)*(P.n+1) →
      k*slot P.V X i + addrs (P.n+1) negC l i < 2^P.V :=
    fun i hi => by
      linarith only [lim, Nat.mul_le_mul_left k (hb i hi),
        addrs_bound (P.n+1) negC l i, Nat.zero_le (total posC l)]
  have lim₂ : ∀ i, i < (P.n+1)*(P.n+1)*(P.n+1) →
      k*2^(P.aH-1) + addrs (P.n+1) posC l i < 2^P.V :=
    fun i hi => by
      linarith only [lim, Nat.mul_le_mul_left k (hb' i hi),
        addrs_bound (P.n+1) posC l i, Nat.zero_le (total negC l)]
  packSum_injective P.V _ (fun e => k*slot P.V X e + addrs (P.n+1) negC l e)
    (fun e => k*2^(P.aH-1) + addrs (P.n+1) posC l e) lim₁ lim₂
    (by
      rw [packSum_add, packSum_add, packSum_mul,
        packed_eq P negC l hf, packed_eq P posC l hf, ← hX]
      rw [packSum_mul _ _ k (fun _ => 2^(P.aH-1)), ← hZ]
      exact he)

theorem agrees_eval (P : Params) (X k : ℕ) (l : List Mono) (h : 1 ≤ P.V ∧ dataOk P X = true)
    (ha : agrees P X k l = true) (x y z : ℝ) :
    (k:ℝ)*pEval P X x y z = evalList l x y z :=
  have hf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
  have hm := Phi_congr (P.n+1) (weights x y z)
    (f := fun e => k*slot P.V X e + addrs (P.n+1) negC l e)
    (g := fun e => k*2^(P.aH-1) + addrs (P.n+1) posC l e)
    (agrees_digits P X k l h ha)
  by
    rw [Phi_add, Phi_add, Phi_smul] at hm
    rw [Phi_smul _ _ k (fun _ => 2^(P.aH-1))] at hm
    linarith only [hm, phi_terms _ l hf x y z, congrArg (fun z : ℝ => (k:ℝ)*z) (phi_code P X x y z)]

end T20.Bern

