import T20.GapOrdinary.Combined
import T20.GapOrdinary.Boxes

noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Bern.Sorted Finset

theorem joint_value (n : ℕ) (u v : ℕ → ℝ) (p q f g : ℕ → ℕ) :
    Phi (n+2) (hwω (n+1) u v) (joint n p q f g) =
      amount p u v * Phi (n+1) (hwω n u v) f +
      amount q u v * Phi (n+1) (hwω n u v) g := by
  unfold joint
  rw [Phi_add,phi_lifted,phi_lifted]

theorem base_value (P : Params) (u v : ℕ → ℝ) :
    Phi (P.n+1) (hwω P.n u v) (base P) = (P.A:ℝ) * Jv P.n u v := by
  unfold base
  rw [Phi_smul, Phi_cJ]
  rfl

theorem safe {P : Params} {R : Region} {X Y p : ℕ} {q : ℕ → ℕ} (hp : Pre P)
    (pos : 0 < p) (ok : test P (fun _ => p) q X Y = true) : Boxes.SafeAt P R X Y := by
  intro u v hu hv region badX badY
  exact
    let ⟨_,_,_,_,atB⟩ := region
    let ⟨f,hX,hf,_,neg⟩ := badX
    let ⟨g,hY,hg,nonpos,_⟩ := badY
    have x := lower P hp hX hY (below P hf) (below P hg) ok
    have m := Phi_mono (P.n+2) (hwω (P.n+1) u v)
      (W3_hw_nonneg (P.n+1) u v hu hv) x
    have positive : 0 < amount (fun _ => p) u v := by
      rw [constant_amount]
      exact mul_pos (Nat.cast_pos.mpr pos) (mul_pos (mul_pos (atB 0).1 (atB 1).1) (atB 2).1)
    have h1 := mul_lt_mul_of_pos_left (neg rfl) positive
    have h2 := mul_le_mul_of_nonneg_left nonpos (amount_nonneg q u v hu hv)
    by
      rw [joint_value, joint_value, base_value] at m
      exact (not_lt_of_ge m) (add_lt_add_of_lt_of_le h1 h2)


#print axioms safe
end T20.GapOrdinary.Raise
