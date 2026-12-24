import T20.GapOrdinary.Ticket

noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Bern.Sorted Finset

theorem start_le (p : ℕ → ℕ) (u v : ℕ → ℝ) (hu : ∀ i,0 ≤ u i) (hv : ∀ i,0 ≤ v i) :
    amount (fun _ => 1) u v ≤ amount (fun i => p i + 1) u v := by
  refine sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le (p i))))
    (mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg (hu 0) _) (pow_nonneg (hv 0) _))
        (mul_nonneg (pow_nonneg (hu 1) _) (pow_nonneg (hv 1) _)))
      (mul_nonneg (pow_nonneg (hu 2) _) (pow_nonneg (hv 2) _)))

theorem both {P : Params} {R : Region} {X Y : ℕ} {p q : ℕ → ℕ} (hp : Pre P)
    (ok : test P (fun i => p i + 1) q X Y = true) : Boxes.SafeAt P R X Y := by
  intro u v hu hv region badX badY
  exact
    let ⟨_,_,_,_,atB⟩ := region
    let ⟨f,hX,hf,_,neg⟩ := badX
    let ⟨g,hY,hg,nonpos,_⟩ := badY
    have x := lower P hp hX hY (below P hf) (below P hg) ok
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


#print axioms both
end T20.GapOrdinary.Raise

end

namespace T20.GapOrdinary.Variable
open Boxes CAP CAP.Bernstein Bern Bern.Sorted
noncomputable section

inductive Ticket where
  | outside
  | scalar (p q : ℕ)
  | raised (p word : ℕ)
  | split (axis : ℕ) (low high : Ticket)

def check (P : Params) : Ticket → Region → ℕ → ℕ → Bool
  | .outside, s, _, _ => decide (¬allowed s)
  | .scalar p q, _, X, Y => activeLeaf P p q X Y
  | .raised p word, _, X, Y =>
      Raise.test P (fun i => slot 64 p i + 1) (slot 64 word) X Y
  | .split a l r, s, X, Y =>
      check P l (step s a 0) (child P a 0 X) (child P a 0 Y) &&
      check P r (step s a 1) (child P a 1 X) (child P a 1 Y)

theorem sound {P : Params} (hp : Pre P) (t : Ticket) (s : Region) (X Y : ℕ)
    (h : check P t s X Y = true) : SafeAt P s X Y := by
  induction t generalizing s X Y with
  | outside => exact Boxes.empty (of_decide_eq_true h)
  | scalar p q => exact Boxes.keep (active_valid_safe P hp (.leaf p q) X Y h)
  | raised p word =>
    exact Raise.both (p:=slot 64 p) (q:=slot 64 word) hp h
  | split a l r ih jh =>
    exact
      let c := Bool.and_eq_true_iff.mp h
      Boxes.join hp a (ih _ _ _ c.1) (jh _ _ _ c.2)

#print axioms sound
end
end T20.GapOrdinary.Variable
