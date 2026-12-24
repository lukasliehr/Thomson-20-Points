import CAP.Subdivision.BernSound

/-!
# A08. Simultaneous subdivision of slack and negative Gram determinant

Lean4CAP E11 proves a sign on a full box. The structural certificates
instead test a polynomial on the intersection with the Gram cone. The
two arrays below describe the slack and the negative determinant. Both
are rounded down. A putative counterexample must therefore survive in
the very same half of each array, including on their shared cut.

The half-array substitutions and the root-change identities are adapted
from Lean4CAP CAP/Subdivision/BernSound.lean (f307423).
-/

namespace T20.Bern
open CAP CAP.Bernstein Finset

def Bad (P : Params) (X : ℕ) (u v : ℕ → ℝ) (strict : Bool) : Prop :=
  ∃ f : ℕ → ℕ, X = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f ∧
    (∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → f e ≤ 2 * P.A * cJ P.n e) ∧
    Phi (P.n+1) (hwω P.n u v) f ≤ (P.A : ℝ) * Jv P.n u v ∧
    (strict = true → Phi (P.n+1) (hwω P.n u v) f < (P.A : ℝ) * Jv P.n u v)

theorem transport {f f' J J' A t : ℝ} {s : Bool} (ht : 0 < t)
    (hJ : t * J' = J) (hF : t * f' ≤ f)
    (h : f ≤ A * J) (hs : s = true → f < A * J) :
    f' ≤ A * J' ∧ (s = true → f' < A * J') :=
  have e : t * (A * J') = A * J := (mul_left_comm t A J').trans (congrArg (A * ·) hJ)
  ⟨le_of_mul_le_mul_left ((hF.trans h).trans_eq e.symm) ht,
   fun he => lt_of_mul_lt_mul_left ((hF.trans_lt (hs he)).trans_eq e.symm) ht.le⟩

theorem descend (P : Params) (hp : Pre P) (a X : ℕ) {s : Bool} {u v : ℕ → ℝ}
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) (bad : Bad P X u v s) :
    if u (min a 2) ≤ v (min a 2) then
      (∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2))/2) b) ∧
      Bad P (child P a 0 X) u (updR v (min a 2) ((v (min a 2) - u (min a 2))/2)) s
    else
      (∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b) ∧
      (∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2))/2) b) ∧
      Bad P (child P a 1 X) (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2)-v (min a 2))/2)) s := by
  obtain ⟨f, hX, hf, hbad, hstrict⟩ := bad

  obtain ⟨hV, hn, hfit⟩ := hp
  have hV2 : 2 ^ (P.V - 1) ≤ 2 ^ P.V := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have ha2 : min a 2 ≤ 2 := Nat.min_le_right a 2
  have hfV : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → f e < 2 ^ P.V := fun e he =>
    lt_of_lt_of_le (entries_lt P ⟨hV, hn, hfit⟩ f hf e he) hV2
  have hf'V : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → f e / 2 ^ P.n < 2 ^ P.V := fun e he =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (hfV e he)
  have e0 : child P a 0 X = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
      (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => f e / 2 ^ P.n)) := by
    show half P.n (sel a (vs1 P) (vs2 P) (vs3 P)) (sel a (msk1 P) (msk2 P) (msk3 P)) (floorN P X) = _
    rw [hX, (geom P a).1, (geom P a).2, floorN_eq P hV hn f hfV, half_rep P.V P.n (min a 2) hV _ hf'V]
  have e1' : child P a 1 X = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
      (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => f e / 2 ^ P.n)) := by
    show halfR P.n (sel a (vs1 P) (vs2 P) (vs3 P)) (sel a (msk1 P) (msk2 P) (msk3 P)) (floorN P X) = _
    rw [hX, (geom P a).1, (geom P a).2, floorN_eq P hV hn f hfV, halfR_rep P.V P.n (min a 2) hV _ hf'V]
  -- the array and its floor
  have e2 : (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n)
      ≤ Phi (P.n + 1) (hwω P.n u v) f := by
    have h0 := Phi_mono (P.n + 1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv)
      (f := fun e => 2 ^ P.n * (f e / 2 ^ P.n)) (g := f) (fun e _ => Nat.mul_div_le (f e) (2 ^ P.n))
    rw [Phi_smul] at h0
    push_cast at h0
    exact h0
  have h2pos : (0 : ℝ) < 2 ^ P.n := by positivity
  split
  · rename_i huv
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e1 : Phi (P.n + 1) (hwω P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => f e / 2 ^ P.n))
        = Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n) := by
      rw [Phi_col2 P.n (min a 2) ha2]
      refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
      unfold hwω
      by_cases hb : b = min a 2
      · rw [hb, updR_self, updR_self, updR_self]
        have ea : ((1 : ℕ) : ℝ) * u (min a 2) + ((0 : ℕ) : ℝ) * ((v (min a 2) - u (min a 2)) / 2) = u (min a 2) := by
          push_cast
          ring
        have eb : ((1 : ℕ) : ℝ) * u (min a 2) + ((2 : ℕ) : ℝ) * ((v (min a 2) - u (min a 2)) / 2) = v (min a 2) := by
          push_cast
          ring
        rw [ea, eb]
      · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]
    have e3 : (2 : ℝ) ^ P.n * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v u _ (fun _ _ => rfl) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self]; ring)
    exact ⟨hv', _, e0, half_bound P.n (min a 2) P.A ha2 1 2 1 0 linP_half f hf,
      transport h2pos e3 (by rw [e1]; exact e2) hbad hstrict⟩
  · rename_i hnot
    have huv := le_of_not_ge hnot
    have hu' : ∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        exact hv _
      · rw [updR_ne _ _ _ _ hb]
        exact hu b
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e1 : Phi (P.n + 1) (hwω P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => f e / 2 ^ P.n))
        = Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n) := by
      rw [Phi_col2 P.n (min a 2) ha2]
      refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
      unfold hwω
      by_cases hb : b = min a 2
      · rw [hb, updR_self, updR_self, updR_self, updR_self]
        have ea : ((1 : ℕ) : ℝ) * v (min a 2) + ((2 : ℕ) : ℝ) * ((u (min a 2) - v (min a 2)) / 2) = u (min a 2) := by
          push_cast
          ring
        have eb : ((1 : ℕ) : ℝ) * v (min a 2) + ((0 : ℕ) : ℝ) * ((u (min a 2) - v (min a 2)) / 2) = v (min a 2) := by
          push_cast
          ring
        rw [ea, eb]
      · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]
    have e3 : (2 : ℝ) ^ P.n * Jv P.n (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v _ _ (fun b hb => updR_ne _ _ _ _ hb) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self, updR_self]; ring)
    exact ⟨hu', hv', _, e1', half_bound P.n (min a 2) P.A ha2 1 0 1 2 linP_halfR f hf,
      transport h2pos e3 (by rw [e1]; exact e2) hbad hstrict⟩

end T20.Bern
