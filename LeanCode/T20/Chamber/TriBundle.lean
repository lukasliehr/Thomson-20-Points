import T20.Chamber.TriWeight
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

structure Bundle where
  ρ : A → A
  blocks : List Sums.Unit

def bundle (W : Certificate) (t : T) (ρ : A → A) : List Sums.Unit → R
  | [] => R.nat 0
  | b::bs => weight W t ρ b.form.w * poly b ρ + bundle W t ρ bs

def accepts (r : Chamber.Row) (t : T) (bs : List Sums.Unit) : Bool :=
  bs.all fun b => b.form.w != 2 || decide (triangle (matrix r) (u t) (v t) (w t))

theorem bundle_lower {W : Certificate} {r : Chamber.Row} {Y : Config} {t : T}
    (rangeOK : W.rangeOK r) (hy : Eligible r Y) (box : RestrictedBox r Y)
    (ρ : A → A) {bs : List Sums.Unit} (h : accepts r t bs = true) :
    0 ≤ value W Y t (bundle W t ρ bs) := by
  induction bs with
  | nil => simp [bundle,value]
  | cons b bs ih =>
    simp only [accepts,List.all_cons,Bool.and_eq_true] at h
    have h0 : permitted r t b.form.w := by
      intro e
      simpa [e] using h.1
    rw [bundle,value,R.val_add,R.val_mul]
    refine add_nonneg (mul_nonneg (safe rangeOK hy box ρ h0) ?_) (ih h.2)
    change 0 ≤ value W Y t (poly b ρ)
    rw [poly_eval]
    exact b.nonnegative .. 

#print axioms bundle_lower
end
end T20.Chamber.Price.Tri
