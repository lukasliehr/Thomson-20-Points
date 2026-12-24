import T20.SepZonal

/-!
# A kernel checker for zonal powers

Check a zero polynomial by Kronecker substitution at the degree and
coefficient limits given in the data. A zero multiplier removes the
need to supply a second copy of the coefficient tensor.
-/
noncomputable section
namespace T20.Rank.Zonal
open Separation Separation.Poly CAP.Bernstein
open scoped RealInnerProductSpace

structure Formula where
  n : ℕ
  num : List ℤ
  denominator : ℕ
  scale : ℕ
  modes : List Mode

namespace Formula

variable (f : Formula)

def val (t : ℝ) : ℝ := eval t f.num / f.denominator

def diff : Expr := .lit f.scale * poly (x*y+z) f.num - expansion f.modes 0

def params : Params := ⟨f.n+1, 256, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩

def certified : Bool :=
  decide (0 < f.denominator) && (decide (0 < f.scale) &&
    ((f.num.sum == (f.denominator : ℤ)) && Separation.Poly.check f.params 0 0 f.diff))

variable {f}

theorem certified.parts (h : f.certified = true) :
    0 < (f.denominator : ℝ) ∧ 0 < (f.scale : ℝ) ∧
    f.num.sum = (f.denominator : ℤ) ∧ Separation.Poly.check f.params 0 0 f.diff = true := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1,h.2.2⟩

theorem one (h : f.certified = true) : f.val 1 = 1 := by
  rw [val, eval_one, (certified.parts h).2.2.1, Int.cast_natCast,
    div_self (certified.parts h).1.ne']

theorem identity (h : f.certified = true) (u v : V) :
    (f.scale : ℝ) * eval ⟪u,v⟫ f.num = atPair (expansion f.modes 0) u v :=
  have hz := check_sound (certified.parts h).2.2.2 (u 0) (v 0) (planar u v)
  by
    simp only [diff, sub_value, Expr.v_mul, Expr.v_lit, poly_value, Nat.cast_zero,
      zero_mul, sub_eq_zero] at hz
    simpa only [asPair, at_dot] using! hz

theorem psd (h : f.certified = true) {Y : Config} (ha : admissible Y) :
    PosKernel (fun i j => f.val (gram Y i j)) :=
  let ⟨hd,hs,_⟩ := certified.parts h
  have hp := (expansion_pos ha f.modes 0).scale (mul_nonneg (inv_nonneg.mpr hd.le)
    (inv_nonneg.mpr hs.le))
  hp.congr (fun i j => by
    rw [← identity h, val, gram]
    rw [mul_assoc, inv_mul_cancel_left₀ hs.ne', div_eq_inv_mul])

end Formula
end T20.Rank.Zonal

