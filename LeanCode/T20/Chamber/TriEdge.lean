import T20.Chamber.TriPiece
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

def weightR (e : Edge) (a : A) :=
  (sigma 5 fun c => (sigma 5 fun f =>
    R.int (Octa.sdig 64 e.table (5*f.val+c.val)) * modeR a f.val)^2).divide (2^86)

theorem weight_eval (W : Certificate) (Y : Config) (t : T) (e : Edge) (a : A) :
    value W Y t (weightR e a) = e.weight (arg W Y t a) := by
  simp only [Edge.weight,weightR,value,R.val_div _ _ (by decide : 0 < 2^86),
    Nat.cast_pow,Nat.cast_ofNat,sigma_val,R.val_pow,sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [show (2:ℝ)^86 = ((2:ℝ)^43)^2 by ring, ←div_pow]
  apply congrArg (fun z : ℝ => z^2)
  rw [sum_div]
  refine sum_congr rfl fun f _ => ?_
  have p := mode_at W Y t a f.val
  unfold value at p
  rw [R.val_mul,R.val_int,p,div_mul_eq_mul_div]

def phiR (a : A) (p x y : R) :=
  let h := R.nat 1+p-x-y
  h-Circuit.frac (rate a)*h^2+Circuit.frac (lossRate a)*(x-y)^2

theorem phi_eval (W : Certificate) (Y : Config) (t : T) (a : A) (p x y : R) :
    value W Y t (phiR a p x y) = TwoFace.phi (rate a) (lossRate a)
      (value W Y t p) (value W Y t x) (value W Y t y) := by
  simp only [value,TwoFace.phi,phiR,R.val_mul,R.val_sub,R.val_add,R.val_pow,
    Circuit.frac_val,R.val_nat,Nat.cast_one]

def alignedEdge (t : T) (e : Edge) (s : Bool) :=
  let z := e.vertex s
  has t (label e.i e.j) && has t (between e.i z) && has t (between e.j z)

def paymentR (W : Certificate) (t : T) (e : Edge) (s : Bool) :=
  let a := which t (label e.i e.j)
  let b := which t (between e.i (e.vertex s))
  let c := which t (between e.j (e.vertex s))
  weightR e a * phiR (e.choice s) (U W t a) (U W t b) (U W t c)

theorem phys {t : T} {i j : Label} (ne : i ≠ j) (h : has t (between i j) = true)
    (W : Certificate) (Y : Config) :
    value W Y t (U W t (which t (between i j))) = product Y i j := by
  rw [uval,show key t (which t (between i j)) = between i j from beq_iff_eq.mp h,raw]
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [between,min_eq_left lt.le,max_eq_right lt.le,consistent _ _ lt]
  · rw [between,min_eq_right gt.le,max_eq_left gt.le,consistent _ _ gt]
    exact real_inner_comm .. 

theorem paymentR_value {r : Chamber.Row} {e : Edge} {t : T} (ok : e.valid r) (s : Bool)
    (h : alignedEdge t e s = true) (W : Certificate) (Y : Config) :
    value W Y t (paymentR W t e s) = e.amount W Y s := by
  simp only [alignedEdge,Bool.and_eq_true] at h
  have ht : triangle (matrix r) e.i e.j (e.vertex s) := by
    cases s
    · exact ok.2.2.1
    · exact ok.2.2.2.1
  have p : value W Y t (U W t (which t (label e.i e.j))) = product Y e.i e.j := by
    rw [uval,show key t (which t (label e.i e.j)) = label e.i e.j from beq_iff_eq.mp h.1.1,
      raw,consistent _ _ ok.1]
  unfold paymentR
  rw [show ∀ x y, value W Y t (x*y) = value W Y t x * value W Y t y from fun x y => R.val_mul x y _ _ _,
      weight_eval,indexed h.1.1,phi_eval,p,phys ht.2.2.1.symm h.1.2,phys ht.2.1 h.2]
  rfl

#print axioms paymentR_value
end
end T20.Chamber.Price.Tri
