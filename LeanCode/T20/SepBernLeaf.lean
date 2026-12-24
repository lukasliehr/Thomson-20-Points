import T20.SepBernDescent

/-!
# A08. Nonnegative multipliers for the Gram determinant

Each leaf supplies two integers p > 0, q ≥ 0. We compare p times the
slack plus q times minus the determinant with zero. This is one packed
coefficient comparison after checking the bit budget of both sides.
-/
namespace T20.Bern
open CAP CAP.Bernstein Finset

def leafOk (P : Params) (p q X Y : ℕ) : Bool :=
  Nat.ble 1 p &&
    Nat.blt (Nat.shiftLeft (Nat.mul (Nat.add p q) (Nat.mul 2 P.A)) (Nat.mul 3 P.n))
      (Nat.shiftLeft 1 (Nat.sub P.V 1)) &&
    UniPos.geTest P.V (cube P.n) (Nat.add (Nat.mul p X) (Nat.mul q Y))
      (Nat.mul (Nat.mul (Nat.add p q) P.A) (binomJ P))

def Safe (P : Params) (X Y : ℕ) : Prop :=
  ∀ u v : ℕ → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
    Bad P X u v true → Bad P Y u v false → False

private theorem combo {f g A p q : ℕ} (hf : f ≤ 2*A) (hg : g ≤ 2*A) :
    p*f + q*g ≤ (p+q)*(2*A) :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hg)).trans_eq
    (Nat.add_mul _ _ _).symm

theorem leaf_sound (P : Params) (hp : Pre P) (p q X Y : ℕ)
    (h : leafOk P p q X Y = true) : Safe P X Y := by
  intro u v hu hv hx hy
  have h' : (Nat.ble 1 p && Nat.blt (((p+q)*(2*P.A)) <<< (3*P.n)) (1 <<< (P.V-1)) &&
      UniPos.geTest P.V ((P.n+1)*(P.n+1)*(P.n+1)) (p*X+q*Y) ((p+q)*P.A*binomJ P)) = true := h
  have h0 := Bool.and_eq_true_iff.mp h'
  have lo : 1 ≤ p := by simpa only [Nat.ble_eq] using (Bool.and_eq_true_iff.mp h0.1).1
  have bound : (p+q)*(2*P.A)*2^(3*P.n) < 2^(P.V-1) := by
    simpa only [Nat.blt_eq, Nat.shiftLeft_eq, one_mul] using (Bool.and_eq_true_iff.mp h0.1).2
  obtain ⟨f, hX, hf, _, hfx⟩ := hx
  obtain ⟨g, hY, hg, hgy, _⟩ := hy
  have bound₁ : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) →
        (p+q) * (2*P.A) * cJ P.n e < 2^(P.V-1) :=
    fun e _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (cJ_le P.n e)) bound
  have hf' : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → p*f e + q*g e < 2^(P.V-1) :=
    fun e he => lt_of_le_of_lt
      (combo (A := P.A * cJ P.n e) (by simpa [Nat.mul_assoc] using hf e he)
        (by simpa [Nat.mul_assoc] using hg e he))
      (by simpa only [Nat.mul_assoc] using bound₁ e he)
  have hg' : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → (p+q)*P.A*cJ P.n e < 2^(P.V-1) :=
    fun e he => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (show P.A ≤ 2*P.A by omega))) (bound₁ e he)
  have test := h0.2
  have hcmp := UniPos.geTest_sound P.V _ (fun e => p*f e + q*g e) (fun e => (p+q)*P.A*cJ P.n e)
    hp.1 hf' hg' (by simpa only [packSum_add, packSum_mul, binomJ_eq, hX, hY] using test)
  have hm := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv) hcmp
  have hlo := mul_lt_mul_of_pos_left (hfx rfl) (show (0:ℝ) < p by exact_mod_cast lo)
  have hhi := mul_le_mul_of_nonneg_left hgy (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  simp only [Phi_add, Phi_smul, Phi_cJ, Nat.cast_mul, Nat.cast_add] at hm
  unfold Jv at hlo hhi
  linarith only [hlo, hhi, hm]


end T20.Bern

