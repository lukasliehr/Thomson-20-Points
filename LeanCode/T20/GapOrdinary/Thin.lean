import T20.GapOrdinary.Variable

noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Bern.Sorted Finset

def enc10 (P : Params) (p : ℕ → ℕ) (X : ℕ) :=
  factor P.n P.V p * expand P.V (P.n+1) 10 X

def test10 (P : Params) (p q : ℕ → ℕ) (X Y : ℕ) : Bool :=
  Nat.ble (P.n+1) (2^10) && Nat.ble ((P.n+1)*(P.n+1)) (2^10) &&
    Nat.blt (peak P) (2^P.V) &&
    Nat.blt (budget P.n (peak P) p + budget P.n (peak P) q) (2^(P.V-1)) &&
    UniPos.geTest P.V (cube (P.n+1)) (enc10 P p X + enc10 P q Y)
      (enc10 P p (P.A*binomJ P) + enc10 P q (P.A*binomJ P))

variable {P : Params} {f g p q : ℕ → ℕ} {X Y : ℕ}

theorem lower10 (P : Params) (hp : Pre P)
    (hx : X = packSum P.V (cube P.n) f)
    (hy : Y = packSum P.V (cube P.n) g)
    (hf : ∀ j < cube P.n, f j ≤ peak P) (hg : ∀ j < cube P.n, g j ≤ peak P)
    (ok : test10 P p q X Y = true) :
    ∀ i < cube (P.n+1), joint P.n p q (base P) (base P) i ≤ joint P.n p q f g i := by
  simp only [test10, Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq] at ok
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
        simpa only [packSum_add, link hf, link hg, link B, base_sum, enc10, hx, hy] using testOK)


theorem both10 {P : Params} {R : Region} {X Y : ℕ} {p q : ℕ → ℕ} (hp : Pre P)
    (ok : test10 P (fun i => p i + 1) q X Y = true) : SafeOn P R X Y := by
  intro u v hu hv region badX badY
  exact
    let ⟨_,_,_,atB⟩ := region
    let ⟨f,hX,hf,_,neg⟩ := badX
    let ⟨g,hY,hg,nonpos,_⟩ := badY
    have x := lower10 P hp hX hY (below P hf) (below P hg) ok
    have m := Phi_mono (P.n+2) (hwω (P.n+1) u v)
      (W3_hw_nonneg (P.n+1) u v hu hv) x
    have positive : 0 < amount (fun i => p i + 1) u v := by
      refine lt_of_lt_of_le ?_ (start_le p u v hu hv)
      rw [constant_amount]
      exact mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ 0)) (mul_pos (mul_pos (atB 0).1 (atB 1).1) (atB 2).1)
    have h1 := mul_lt_mul_of_pos_left (neg rfl) positive
    have h2 := mul_le_mul_of_nonneg_left nonpos (amount_nonneg q u v hu hv)
    by
      rw [joint_value, joint_value, base_value] at m
      exact (not_lt_of_ge m) (add_lt_add_of_lt_of_le h1 h2)


#print axioms both10
end T20.GapOrdinary.Raise

end

namespace T20.GapOrdinary.Thin
open CAP CAP.Bernstein Bern Bern.Sorted
noncomputable section

inductive Ticket where
  | outside
  | scalar (p q : ℕ)
  | raised (p word : ℕ)
  | split (axis : ℕ) (low high : Ticket)

def check (P : Params) : Ticket → Region → ℕ → ℕ → Bool
  | .outside, s, _, _ => decide (¬possible s)
  | .scalar p q, _, X, Y => activeLeaf P p q X Y
  | .raised p word, _, X, Y =>
      Raise.test10 P (fun i => slot 64 p i + 1) (slot 64 word) X Y
  | .split a l r, s, X, Y =>
      check P l (step s a 0) (child P a 0 X) (child P a 0 Y) &&
      check P r (step s a 1) (child P a 1 X) (child P a 1 Y)

theorem sound {P : Params} (hp : Pre P) (t : Ticket) (s : Region) (X Y : ℕ)
    (h : check P t s X Y = true) : SafeOn P s X Y := by
  induction t generalizing s X Y with
  | outside => exact Sorted.empty (of_decide_eq_true h)
  | scalar p q => exact Sorted.keep (active_valid_safe P hp (.leaf p q) X Y h)
  | raised p word =>
    exact Raise.both10 (p:=slot 64 p) (q:=slot 64 word) hp h
  | split a l r ih jh =>
    exact
      let c := Bool.and_eq_true_iff.mp h
      Sorted.join hp a (ih _ _ _ c.1) (jh _ _ _ c.2)

theorem restore {P : Params} {s : Region} {x y a b : ℕ} (hx : a=x) (hy : b=y)
    (h : SafeOn P s a b) : SafeOn P s x y :=
  hx ▸ hy ▸ h

#print axioms sound
end
end T20.GapOrdinary.Thin
