import T20.GapOrdinary.Identity

noncomputable section
namespace T20.GapOrdinary
open T20.Crossing (R)
open CAP.Bernstein Gap Bern

/-- Preserve the exact cap cut. The chord lower endpoint 0.666
is strictly smaller than the sharp endpoint of the analytic domain. -/
def OnArc (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1 ∧ productAt (chord x) ≤ 0.778

theorem at_coord {x : ℝ} (h : x ∈ Set.Icc (-1:ℝ) 0.778) : OnArc (coordinate x) :=
  ⟨coordinate_mem h, (product_coordinate h).le.trans h.2⟩

def GuardedSign (p : Params) (X Y : ℕ) := ∀ x y z : ℝ, OnArc x → OnArc y → OnArc z →
    pEval p Y x y z ≤ 0 → 0 ≤ pEval p X x y z

theorem from_guard {w : Witness} {P : Params} {X Y d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (px : signedIdentity (chart w) P X d = true)
    (py : signedIdentity obstruction P Y e = true) (ok : GuardedSign P X Y) : Ordinary w :=
  fun x y z hx hy hz det0 =>
    let a := coordinate x
    let b := coordinate y
    let c := coordinate z
    have neg : pEval P Y a b c ≤ 0 := by
      have t := (signed_sound_R he py a b c).symm.trans (obstruction_val a b c)
      simpa only [zero_mul] using (div_le_iff₀ (show (0:ℝ)<e by exact_mod_cast he)).mp
        (t.le.trans (neg_nonpos.mpr (by simpa only [a,b,c,product_coordinate hx, product_coordinate hy, product_coordinate hz] using det0)))
    let sx := at_coord hx
    let sy := at_coord hy
    let sz := at_coord hz
    have mul := (div_nonneg (ok a b c sx sy sz neg) (Nat.cast_nonneg d)).trans_eq
      ((signed_sound_R hd px a b c).symm.trans (chart_val w a b c sx.1 sy.1 sz.1))
    have pos := pow_pos (mul_pos (mul_pos (chord_pos sx.1) (chord_pos sy.1)) (chord_pos sz.1)) 3
    by simpa only [a, b, c, product_coordinate hx, product_coordinate hy, product_coordinate hz] using
      (nonneg_of_mul_nonneg_right mul pos)

#print axioms from_guard
end T20.GapOrdinary
