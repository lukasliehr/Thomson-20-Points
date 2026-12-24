import T20.GapOrdinary.Mid

noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Finset

theorem positive {P : Params} {X : ℕ} {u v : ℕ → ℝ}
    (hn : 0 < P.n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : Bad P X u v true) :
    0 < (u 0 + v 0) * (u 1 + v 1) * (u 2 + v 2) := by
  obtain ⟨f, _, _, _, neg⟩ := h
  have nonnegative : 0 ≤ Phi (P.n+1) (hwω P.n u v) f :=
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (W3_hw_nonneg P.n u v hu hv i)
  have hpos := lt_of_le_of_lt nonnegative (neg rfl)
  have hbound : 0 ≤ (u 0 + v 0) * (u 1 + v 1) * (u 2 + v 2) :=
    mul_nonneg (mul_nonneg (add_nonneg (hu _) (hv _)) (add_nonneg (hu _) (hv _)))
      (add_nonneg (hu _) (hv _))
  refine lt_of_le_of_ne hbound fun eq => ?_
  unfold Jv at hpos
  rw [← mul_pow, ← mul_pow, ← eq, zero_pow hn.ne', mul_zero] at hpos
  exact (lt_irrefl _) hpos

theorem bothFull {P : Params} {X Y : ℕ} {p q : ℕ → ℕ} (hp : Pre P) (hn : 0 < P.n)
    (ok : test11 P (fun i => p i + 1) q X Y = true) : Safe P X Y := by
  intro u v hu hv badX badY
  exact
    have unit := positive hn hu hv badX
    let ⟨f,hX,hf,_,neg⟩ := badX
    let ⟨g,hY,hg,nonpos,_⟩ := badY
    have x := lower11 P hp hX hY (below P hf) (below P hg) ok
    have m := Phi_mono (P.n+2) (hwω (P.n+1) u v)
      (W3_hw_nonneg (P.n+1) u v hu hv) x
    have pos : 0 < amount (fun i => p i + 1) u v := by
      refine lt_of_lt_of_le ?_ (start_le p u v hu hv)
      rw [constant_amount]
      exact mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ 0)) unit
    have h1 := mul_lt_mul_of_pos_left (neg rfl) pos
    have h2 := mul_le_mul_of_nonneg_left nonpos (amount_nonneg q u v hu hv)
    by
      rw [joint_value, joint_value, base_value] at m
      exact (not_lt_of_ge m) (add_lt_add_of_lt_of_le h1 h2)
end T20.GapOrdinary.Raise

namespace T20.GapOrdinary.Whole
open CAP CAP.Bernstein Bern

inductive Ticket where
  | scalar (p q : ℕ)
  | raised (p word : ℕ)
  | split (a : ℕ) (l r : Ticket)

def check (P : Params) : Ticket → ℕ → ℕ → Bool
  | .scalar p q, X, Y => activeLeaf P p q X Y
  | .raised p word, X, Y =>
      Nat.ble 1 P.n && Raise.test11 P (fun i => slot 64 p i + 1) (slot 64 word) X Y
  | .split a l r, X, Y =>
      check P l (child P a 0 X) (child P a 0 Y) &&
      check P r (child P a 1 X) (child P a 1 Y)

theorem join {P : Params} {X Y : ℕ} (hp : Pre P) (a : ℕ)
    (l : Safe P (child P a 0 X) (child P a 0 Y))
    (r : Safe P (child P a 1 X) (child P a 1 Y)) : Safe P X Y :=
  split_safe P hp a X Y l r

theorem sound {P : Params} (hp : Pre P) (t : Ticket) (X Y : ℕ)
    (h : check P t X Y = true) : Safe P X Y := by
  induction t generalizing X Y with
  | scalar p q => exact active_valid_safe P hp (.leaf p q) X Y h
  | raised p word =>
    exact
      let c := Bool.and_eq_true_iff.mp h
      Raise.bothFull (p:=slot 64 p) (q:=slot 64 word) hp (Nat.le_of_ble_eq_true c.1) c.2
  | split a l r ih jh =>
    exact
      let c := Bool.and_eq_true_iff.mp h
      join hp a (ih _ _ c.1) (jh _ _ c.2)

theorem restore {P : Params} {x y a b : ℕ} (hx : a=x) (hy : b=y)
    (h : Safe P a b) : Safe P x y :=
  hx ▸ hy ▸ h
#print axioms sound
end T20.GapOrdinary.Whole
