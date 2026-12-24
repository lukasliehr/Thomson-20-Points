import T20.SepBernCone

/-! Bind a checked sign to the actual products of three unit vectors. -/
noncomputable section
namespace T20.Bern
open T20.Separation
open CAP.Bernstein

def Span.contains (a : Span) (t : ℝ) : Prop := (a.l:ℝ) ≤ 1000*t ∧ 1000*t ≤ a.h
def Span.coord (a : Span) (t : ℝ) : ℝ := (1000*t - a.l)/(width a:ℝ)

theorem Span.param {a : Span} (hw : 0 < width a) {t : ℝ} (h : a.contains t) :
    (0 ≤ a.coord t ∧ a.coord t ≤ 1) ∧ arg a (a.coord t) = t :=
  have hpos : (0 : ℝ) < width a := by exact_mod_cast hw
  have he : (width a:ℝ) = a.h - a.l := Int.cast_sub _ _
  have hx : 1000*t-a.l ≤ width a := by linarith only [he, h.2]
  ⟨⟨div_nonneg (sub_nonneg.mpr h.1) hpos.le, (div_le_one hpos).mpr hx⟩,
    by
      rw [arg, coord, mul_div_cancel₀ _ hpos.ne']
      ring⟩

def Sign (P : Params) (X Y : ℕ) : Prop :=
  ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
    pEval P Y x y z ≤ 0 → 0 ≤ pEval P X x y z

def ConeOK (P : Params) (Y d : ℕ) (a b c : Span) : Prop :=
  (1 ≤ P.V ∧ dataOk P Y = true) ∧
    0 < width a ∧ 0 < width b ∧ 0 < width c ∧
    agrees P Y (10^9) (cone d a b c) = true

def GramValid (P : Params) (X : ℕ) (a b c : Span) : Prop :=
  ∀ (Y : Config), admissible Y → ∀ i j k,
    a.contains (gram Y i j) → b.contains (gram Y i k) → c.contains (gram Y j k) →
    0 ≤ pEval P X (a.coord (gram Y i j)) (b.coord (gram Y i k)) (c.coord (gram Y j k))

theorem Sign.on_gram {P : Params} {X Y d : ℕ} {a b c : Span} (hs : Sign P X Y)
    (hc : ConeOK P Y d a b c) : GramValid P X a b c :=
  fun Z ha i j k hi hj hk =>
    let ⟨hd,wa,wb,wc,h⟩ := hc
    let ⟨hx,ex⟩ := Span.param wa hi
    let ⟨hy,ey⟩ := Span.param wb hj
    let ⟨hz,ez⟩ := Span.param wc hk
    hs _ _ _ hx hy hz (negDet_le hd h (by rw [ex,ey,ez]; exact gram_det ha i j k))

end T20.Bern

