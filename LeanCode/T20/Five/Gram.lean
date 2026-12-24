import T20.SepBernBox

/-! The Gram constraint for rational pair boxes in Section 13. -/
namespace T20.Five
open T20.Separation
open T20.Bern (det Mono agrees agrees_eval evalList)
open CAP.Bernstein

structure Span where
  l : ℤ
  h : ℤ

def width (a : Span) := a.h - a.l

noncomputable def arg (a : Span) (x : ℝ) : ℝ := (a.l + (width a:ℝ)*x)/100000

/-- Monomials of -10¹⁵ times the Gram determinant, with the common positive scale d. -/
def cone (d : ℕ) (a b c : Span) : List Mono :=
  let u := a.l
  let v := b.l
  let w := c.l
  let i := width a
  let j := width b
  let k := width c
  [⟨0,0,0, d * (100000*(u^2+v^2+w^2) - 10^15 - 2*u*v*w)⟩,
   ⟨1,0,0, d * (2*i*(100000*u-v*w))⟩,
   ⟨0,1,0, d * (2*j*(100000*v-u*w))⟩,
   ⟨0,0,1, d * (2*k*(100000*w-u*v))⟩,
   ⟨2,0,0, d * (100000*i^2)⟩,
   ⟨0,2,0, d * (100000*j^2)⟩,
   ⟨0,0,2, d * (100000*k^2)⟩,
   ⟨1,1,0, d * (-2*i*j*w)⟩,
   ⟨0,1,1, d * (-2*j*k*u)⟩,
   ⟨1,0,1, d * (-2*i*k*v)⟩,
   ⟨1,1,1, d * (-2*i*j*k)⟩]

theorem cone_eval (d : ℕ) (a b c : Span) (x y z : ℝ) :
    evalList (cone d a b c) x y z =
      -(10^15 * (d:ℝ)) * det (arg a x) (arg b y) (arg c z) := by
  simp [evalList, Mono.value, cone, det, arg]
  ring

theorem negDet_le {P : Params} {Y d : ℕ} {a b c : Span}
    (hr : 1 ≤ P.V ∧ dataOk P Y = true) (ha : agrees P Y (10^15) (cone d a b c) = true)
    {x y z : ℝ} (hd : 0 ≤ det (arg a x) (arg b y) (arg c z)) :
    pEval P Y x y z ≤ 0 :=
  have h := agrees_eval _ _ _ _ hr ha x y z
  have k : (0:ℝ) < ((10^15:ℕ) : ℝ) := by positivity
  have hb := mul_nonpos_of_nonpos_of_nonneg (show -(10^15 * (d:ℝ)) ≤ 0 by
    exact neg_nonpos.mpr (by positivity)) hd
  nonpos_of_mul_nonpos_right ((h.trans (cone_eval _ _ _ _ x y z)).trans_le hb) k

def Span.contains (a : Span) (t : ℝ) : Prop := (a.l:ℝ) ≤ 100000*t ∧ 100000*t ≤ a.h
noncomputable def Span.coord (a : Span) (t : ℝ) : ℝ := (100000*t - a.l)/(width a:ℝ)

theorem Span.param {a : Span} (hw : 0 < width a) {t : ℝ} (h : a.contains t) :
    (0 ≤ a.coord t ∧ a.coord t ≤ 1) ∧ arg a (a.coord t) = t :=
  have hpos : (0 : ℝ) < width a := by exact_mod_cast hw
  have he : (width a:ℝ) = a.h - a.l := Int.cast_sub _ _
  have hx : 100000*t-a.l ≤ width a := by linarith only [he, h.2]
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
    agrees P Y (10^15) (cone d a b c) = true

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
    hs _ _ _ hx hy hz (negDet_le hd h (by rw [ex,ey,ez]; exact Bern.gram_det ha i j k))


end T20.Five
