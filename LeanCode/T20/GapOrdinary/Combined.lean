import T20.GapOrdinary.Multiplier

noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Finset

def peak (P : Params) := 2*P.A*2^(3*P.n)
def base (P : Params) (j : ℕ) := P.A * cJ P.n j

def joint (n : ℕ) (p q f g : ℕ → ℕ) :=
  fun j => lifted n p f j + lifted n q g j

def enc (P : Params) (p : ℕ → ℕ) (X : ℕ) :=
  factor P.n P.V p * expand P.V (P.n+1) 16 X

def test (P : Params) (p q : ℕ → ℕ) (X Y : ℕ) : Bool :=
  Nat.ble (P.n+1) (2^16) && Nat.ble ((P.n+1)*(P.n+1)) (2^16) &&
    Nat.blt (peak P) (2^P.V) &&
    Nat.blt (budget P.n (peak P) p + budget P.n (peak P) q) (2^(P.V-1)) &&
    UniPos.geTest P.V (cube (P.n+1)) (enc P p X + enc P q Y)
      (enc P p (P.A*binomJ P) + enc P q (P.A*binomJ P))

variable {P : Params} {f g p q : ℕ → ℕ} {X Y : ℕ}

theorem base_le (P : Params) (j : ℕ) : base P j ≤ peak P :=
  Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (cJ_le _ _)

theorem below (P : Params) {f : ℕ → ℕ}
    (h : ∀ j < cube P.n, f j ≤ 2*P.A*cJ P.n j) :
    ∀ j < cube P.n, f j ≤ peak P :=
  fun j hj => (h j hj).trans (Nat.mul_le_mul_left _ (cJ_le _ _))

theorem base_sum (P : Params) : packSum P.V (cube P.n) (base P) = P.A * binomJ P := by
  unfold base
  rw [packSum_mul, binomJ_eq]
  rfl

theorem lower (P : Params) (hp : Pre P)
    (hx : X = packSum P.V (cube P.n) f)
    (hy : Y = packSum P.V (cube P.n) g)
    (hf : ∀ j < cube P.n, f j ≤ peak P) (hg : ∀ j < cube P.n, g j ≤ peak P)
    (ok : test P p q X Y = true) :
    ∀ i < cube (P.n+1), joint P.n p q (base P) (base P) i ≤ joint P.n p q f g i := by
  simp only [test, Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq] at ok
  exact
    let ⟨⟨⟨⟨hn, hn2⟩, bound⟩, size⟩, testOK⟩ := ok
    have B : ∀ j < cube P.n, base P j ≤ peak P := fun j _ => base_le _ _
    have fits {u v : ℕ → ℕ} (hu : ∀ j < cube P.n, u j ≤ peak P)
        (hv : ∀ j < cube P.n, v j ≤ peak P) :
        ∀ i < cube (P.n+1), joint P.n p q u v i < 2^(P.V-1) :=
      fun i _ => lt_of_le_of_lt
        (Nat.add_le_add (bound_lifted hu p i) (bound_lifted hv q i)) size
    have link {u : ℕ → ℕ} (hu : ∀ j < cube P.n, u j ≤ peak P) (k : ℕ → ℕ) :=
      pack_lifted hn hn2 (fun j hj => lt_of_le_of_lt (hu j hj) bound) k
    UniPos.geTest_sound P.V _ (joint P.n p q f g) (joint P.n p q (base P) (base P))
      hp.1 (fits hf hg) (fits B B) (by
        unfold joint
        simpa only [packSum_add, link hf, link hg, link B, base_sum, enc, hx, hy] using testOK)

end T20.GapOrdinary.Raise
