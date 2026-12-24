import T20.SepBernAgree

/-! The Gram constraint for rational pair boxes in Sections 5, 6 and 10. -/
namespace T20.Bern
open T20.Separation
open CAP.Bernstein

structure Span where
  l : ℤ
  h : ℤ

def width (a : Span) := a.h - a.l

noncomputable def arg (a : Span) (x : ℝ) : ℝ := (a.l + (width a:ℝ)*x)/1000

/-- Monomials of -10⁹ times the Gram determinant, with the common positive scale d. -/
def cone (d : ℕ) (a b c : Span) : List Mono :=
  let u := a.l
  let v := b.l
  let w := c.l
  let i := width a
  let j := width b
  let k := width c
  [⟨0,0,0, d * (1000*(u^2+v^2+w^2) - 10^9 - 2*u*v*w)⟩,
   ⟨1,0,0, d * (2*i*(1000*u-v*w))⟩,
   ⟨0,1,0, d * (2*j*(1000*v-u*w))⟩,
   ⟨0,0,1, d * (2*k*(1000*w-u*v))⟩,
   ⟨2,0,0, d * (1000*i^2)⟩,
   ⟨0,2,0, d * (1000*j^2)⟩,
   ⟨0,0,2, d * (1000*k^2)⟩,
   ⟨1,1,0, d * (-2*i*j*w)⟩,
   ⟨0,1,1, d * (-2*j*k*u)⟩,
   ⟨1,0,1, d * (-2*i*k*v)⟩,
   ⟨1,1,1, d * (-2*i*j*k)⟩]

theorem cone_eval (d : ℕ) (a b c : Span) (x y z : ℝ) :
    evalList (cone d a b c) x y z =
      -(10^9 * (d:ℝ)) * det (arg a x) (arg b y) (arg c z) := by
  simp [evalList, Mono.value, cone, det, arg]
  ring

theorem negDet_le {P : Params} {Y d : ℕ} {a b c : Span}
    (hr : 1 ≤ P.V ∧ dataOk P Y = true) (ha : agrees P Y (10^9) (cone d a b c) = true)
    {x y z : ℝ} (hd : 0 ≤ det (arg a x) (arg b y) (arg c z)) :
    pEval P Y x y z ≤ 0 :=
  have h := agrees_eval _ _ _ _ hr ha x y z
  have k : (0:ℝ) < ((10^9:ℕ) : ℝ) := by positivity
  have hb := mul_nonpos_of_nonpos_of_nonneg (show -(10^9 * (d:ℝ)) ≤ 0 by
    exact neg_nonpos.mpr (by positivity)) hd
  nonpos_of_mul_nonpos_right ((h.trans (cone_eval _ _ _ _ x y z)).trans_le hb) k

end T20.Bern

