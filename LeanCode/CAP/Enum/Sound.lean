module

public import CAP.Interval.Sound
public import CAP.Enum.Kernel
public import CAP.Enum.ListSound

/-!
# E5, finite enumeration: soundness

`tableOk_sound`: if the table is accepted, then for every `k < n` the lower bound of entry `k` is a
lower bound of the register `out` of the program at the point `(x0 + dx * k - B) / 2 ^ p`.
-/

@[expose] public section

namespace CAP.Enum

open CAP.Interval

/-- If the mask test accepts, then every slot is nonnegative in the biased encoding. -/
theorem allHigh_sound (w m x : ℕ) (hw : 1 ≤ w) (h : allHigh w m x = true) :
    ∀ j, j < m → 2 ^ (w - 1) ≤ slot w x j := by
  have h' : (Nat.beq (x &&& ((1 <<< (w - 1)) * ones w m)) ((1 <<< (w - 1)) * ones w m) &&
      Nat.beq (x >>> (w * m)) 0) = true := h
  rw [Bool.and_eq_true, Nat.one_shiftLeft] at h'
  obtain ⟨h1, h2⟩ := h'
  have hx : x < 2 ^ (w * m) := lt_of_shiftRight_eq_zero (Nat.eq_of_beq_eq_true h2)
  have e := Nat.eq_of_beq_eq_true h1
  have hk : 2 ^ w - 2 ^ (w - 1) = 2 ^ (w - 1) := by
    have := two_pow_pred hw
    omega
  rw [ones_eq w m (by omega), ← hk] at e
  have e' : packSum w m (slot w x) &&& ((2 ^ w - 2 ^ (w - 1)) * packSum w m (fun _ => 1)) =
      (2 ^ w - 2 ^ (w - 1)) * packSum w m (fun _ => 1) := by
    rw [packSum_slot w m x hx]
    exact e
  intro j hj
  have hb := slots_bounds_of_and_hi w (w - 1) m (2 ^ w - 2 ^ (w - 1)) (slot w x) (Nat.sub_le w 1)
    (Nat.sub_lt (Nat.two_pow_pos w) (Nat.two_pow_pos (w - 1))) (fun j _ => slot_lt w x j) e' j hj
  rw [hk] at hb
  exact hb.1

/-- **Soundness of the table of enclosures.** -/
theorem tableOk_sound (P : Params) (prog : List Instr) (out w ww x0 dx wits los n : ℕ)
    (h : tableOk P prog out w ww x0 dx wits los n = true) (k : ℕ) (hk : k < n) :
    ((slot P.W los k : ℝ) - 2 ^ (P.W - 1)) / 2 ^ P.p ≤
      (sem P prog [(((x0 + dx * k : ℕ) : ℝ) - 2 ^ (P.W - 1)) / 2 ^ P.p]).getD out 0 := by
  have h1 := (allBelow_iff _ n).mp h k hk
  have h2 : (Nat.blt (x0 + dx * k) (1 <<< P.W) &&
      check P prog (slotsList ww w (wits >>> (ww * w * k))) (x0 + dx * k) 1
        [(out, slot P.W los k, 1 <<< (P.W + 1))]) = true := h1
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.one_shiftLeft] at h2
  obtain ⟨hlt, hc⟩ := h2
  have hs0 : slot P.W (x0 + dx * k) 0 = x0 + dx * k := slot_zero_of_lt P.W _ hlt
  have hs1 : slot P.W (x0 + dx * k) 1 = 0 := by
    rw [slot_eq, Nat.mul_one, Nat.div_eq_of_lt hlt, Nat.zero_mod]
  have henv : ∀ i, i < 1 → Enc P.p (2 ^ (P.W - 1)) (slot P.W (x0 + dx * k) (2 * i))
      (slot P.W (x0 + dx * k) (2 * i + 1))
      (([(((x0 + dx * k : ℕ) : ℝ) - 2 ^ (P.W - 1)) / 2 ^ P.p] : List ℝ).getD i 0) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show Enc P.p (2 ^ (P.W - 1)) (slot P.W (x0 + dx * k) 0) (slot P.W (x0 + dx * k) 1) _
    rw [hs0, hs1]
    have h3 := cst_sound P.p (2 ^ (P.W - 1)) (x0 + dx * k)
    push_cast at h3 ⊢
    exact h3
  exact (check_sound P prog _ _ 1 _ hc _ rfl henv (out, slot P.W los k, 1 <<< (P.W + 1))
    (List.mem_singleton.mpr rfl)).1

end CAP.Enum
