import T20.SepBernBox
namespace T20.Bern.SpokeCone
open CAP.Bernstein
noncomputable section
noncomputable def arg (a : Span) (x : ℝ) : ℝ := (a.l + (width a:ℝ)*x)/10000

/-- Monomials of -10¹² times the Gram determinant, with the common positive scale d. -/
def cone (d : ℕ) (a b c : Span) : List Mono :=
  let u := a.l
  let v := b.l
  let w := c.l
  let i := width a
  let j := width b
  let k := width c
  [⟨0,0,0, d * (10000*(u^2+v^2+w^2) - 10^12 - 2*u*v*w)⟩,
   ⟨1,0,0, d * (2*i*(10000*u-v*w))⟩,
   ⟨0,1,0, d * (2*j*(10000*v-u*w))⟩,
   ⟨0,0,1, d * (2*k*(10000*w-u*v))⟩,
   ⟨2,0,0, d * (10000*i^2)⟩,
   ⟨0,2,0, d * (10000*j^2)⟩,
   ⟨0,0,2, d * (10000*k^2)⟩,
   ⟨1,1,0, d * (-2*i*j*w)⟩,
   ⟨0,1,1, d * (-2*j*k*u)⟩,
   ⟨1,0,1, d * (-2*i*k*v)⟩,
   ⟨1,1,1, d * (-2*i*j*k)⟩]

theorem cone_eval (d : ℕ) (a b c : Span) (x y z : ℝ) :
    evalList (cone d a b c) x y z =
      -(10^12 * (d:ℝ)) * det (arg a x) (arg b y) (arg c z) := by
  simp [evalList, Mono.value, cone, det, arg]
  ring

theorem negDet_le {P : Params} {Y d : ℕ} {a b c : Span}
    (hr : 1 ≤ P.V ∧ dataOk P Y = true) (ha : agrees P Y (10^12) (cone d a b c) = true)
    {x y z : ℝ} (hd : 0 ≤ det (arg a x) (arg b y) (arg c z)) :
    pEval P Y x y z ≤ 0 :=
  have h := agrees_eval _ _ _ _ hr ha x y z
  have k : (0:ℝ) < ((10^12:ℕ) : ℝ) := by positivity
  have hb := mul_nonpos_of_nonpos_of_nonneg (show -(10^12 * (d:ℝ)) ≤ 0 by
    exact neg_nonpos.mpr (by positivity)) hd
  nonpos_of_mul_nonpos_right ((h.trans (cone_eval _ _ _ _ x y z)).trans_le hb) k

def ConeOK (P : Params) (Y d : ℕ) (a b c : Span) : Prop :=
  (1 ≤ P.V ∧ dataOk P Y = true) ∧
    0 < width a ∧ 0 < width b ∧ 0 < width c ∧
    agrees P Y (10^12) (cone d a b c) = true


def GramValid (P : Params) (X : ℕ) (a b c : Span) : Prop :=
  ∀ u v w : ℝ,a.contains (10*u) → b.contains (10*v) → c.contains (10*w) →
    0 ≤ 1-u^2-v^2-w^2+2*u*v*w →
    0 ≤ pEval P X (a.coord (10*u)) (b.coord (10*v)) (c.coord (10*w))
theorem param {a : Span} {t : ℝ} (wa : 0<width a) (ht : a.contains (10*t)) :
    arg a (a.coord (10*t)) = t := by
  have eq := (Span.param wa ht).2
  unfold Bern.arg at eq
  unfold arg
  linarith only [eq]
theorem on_gram {P : Params} {X Y d : ℕ} {a b c : Span} (hs : Sign P X Y)
    (hc : ConeOK P Y d a b c) : GramValid P X a b c := by
  intro u v w hu hv hw gram
  obtain ⟨hd,wa,wb,wc,h⟩ := hc
  apply hs _ _ _ (Span.param wa hu).1 (Span.param wb hv).1 (Span.param wc hw).1
  apply negDet_le hd h
  rw [param wa hu,param wb hv,param wc hw]
  unfold det
  linarith only [gram]
#print axioms on_gram
end
end T20.Bern.SpokeCone
