import T20.SepBernParts

/-!
# Reducing the bit width after exact conversion to Bernstein form

The monomial data require wider lanes than the subsequent subdivision.
The proposed lower enclosures use narrower lanes. Check them at full
precision once, then carry only the smaller packed numbers through the
tree. Neither conversion by Python nor coefficient rounding is trusted.
-/
namespace T20.Bern
open CAP CAP.Bernstein Finset

/-- Copy m lanes of width v to lanes of width w. Cut the number in half
at each level, so each level only moves a linear amount of data. -/
noncomputable def repack (v w : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ x => x)
    (fun k ih m x =>
      let b := min m (Nat.shiftLeft 1 k)
      let offset := Nat.mul v b
      Nat.add (ih b (Nat.land x (mask offset)))
        (Nat.shiftLeft (ih (Nat.sub m b) (Nat.shiftRight x offset)) (Nat.mul w b)))

theorem repack_spec (v w : ℕ) : ∀ k m (f : ℕ → ℕ), m ≤ 2^k →
    (∀ i < m, f i < 2^v) → repack v w k m (packSum v m f) = packSum w m f := by
  intro k
  induction k with
  | zero =>
    exact fun m f hm _ =>
      (show m = 0 ∨ m = 1 from by simp only [pow_zero] at hm; omega).elim
        (fun e => by simp [e, repack, packSum])
        (fun e => by simp [e, repack, packSum])
  | succ k ih =>
    exact fun m f hm hf =>
      let b := min m (1 <<< k)
      have hb : b ≤ m := min_le_left _ _
      have hl : b ≤ 2 ^ k := (min_le_right m (1 <<< k)).trans_eq (Nat.one_shiftLeft _)
      have hr : m - b ≤ 2 ^ k := by
        simp only [b, Nat.one_shiftLeft, pow_succ] at *
        omega
      have hlow : ∀ i < b, f i < 2 ^ v := fun i hi => hf _ (hi.trans_le hb)
      have hhigh : ∀ i < m-b, f (i+b) < 2 ^ v := fun i hi => hf _ (by omega)
      have hleft : repack v w k b ((packSum v m f) &&& mask (v*b)) = packSum w b f := by
        rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, packSum_mod _ _ _ _ hb hlow, ih _ _ hl hlow]
      have hright : repack v w k (m-b) (packSum v m f >>> (v*b)) =
          packSum w (m-b) (fun j => f (j+b)) := by
        rw [Nat.shiftRight_eq_div_pow, packSum_div _ _ _ _ hb hlow, ih _ _ hr hhigh]
      calc
        _ = repack v w k b ((packSum v m f) &&& mask (v*b)) +
              (repack v w k (m-b) (packSum v m f >>> (v*b)) <<< (w*b)) := rfl
        _ = _ := by rw [hleft, hright, Nat.shiftLeft_eq, Nat.mul_comm _ (2^_), ← packSum_split w b m f hb]

/-- Width, offset, denominator of the lane reduction, and log of the padded slot count. -/
structure Compression where
  width : ℕ
  bias : ℕ
  scale : ℕ
  levels : ℕ

def slim (P : Params) (r : Compression) : Params :=
  {P with V := r.width, aH := r.width-2, A := r.bias, th := 0}

/-- The comparisons with the original array are in P.V-bit lanes.
Each side is bounded by twice the sum of the biases times the binomial mask. -/
def budget (P : Params) (r : Compression) : Bool :=
  Nat.ble 2 r.width && Nat.ble P.n r.width && fits (slim P r) &&
  Nat.ble 1 r.scale && Nat.ble (cube P.n) (Nat.shiftLeft 1 r.levels) &&
  Nat.blt (Nat.shiftLeft (Nat.mul 2 (Nat.add P.A (Nat.mul r.scale r.bias))) (Nat.mul 3 P.n))
    (Nat.shiftLeft 1 (Nat.sub P.V 1))

structure Capacity (P : Params) (r : Compression) : Prop where
  enough : 2 ≤ r.width
  pre : Pre (slim P r)
  pos : 1 ≤ r.scale
  span : (P.n+1)*(P.n+1)*(P.n+1) ≤ 2^r.levels
  limit : 2*(P.A + r.scale*r.bias)*2^(3*P.n) < 2^(P.V-1)
theorem capacity {P : Params} {r : Compression} (h : budget P r = true) :
    Capacity P r :=
  have h' : (((((Nat.ble 2 r.width && Nat.ble P.n r.width) && fits (slim P r)) &&
    Nat.ble 1 r.scale) && Nat.ble ((P.n+1)*(P.n+1)*(P.n+1)) (1 <<< r.levels)) &&
    Nat.blt ((2*(P.A + r.scale*r.bias)) <<< (3*P.n)) (1 <<< (P.V-1))) = true := h
  by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.shiftLeft_eq, one_mul] at h'
    exact ⟨h'.1.1.1.1.1, ⟨Nat.le_trans (by decide : 1 ≤ 2) h'.1.1.1.1.1, h'.1.1.1.1.2, h'.1.1.1.2⟩,
      h'.1.1.2, h'.1.2, h'.2⟩

end T20.Bern

