import T20.GeometryOuterCrossCode

open Finset T20.Inner
noncomputable section
namespace T20.Crossing.Code
open T20.Separation T20.GeometryDiagonal
open Edge Kind Site

def Shift : Edge → R → R
  | S, u =>
    let d := u - R.divide (R.nat 57) 80
    d + R.divide (R.nat 625*d^2) 347
  | D, u => -(R.divide (R.nat 17) 20 * (u-R.divide (R.nat 17) 40))
  | _, _ => R.nat 0

theorem shift_val (p : Edge) (u : R) (x y z : ℝ) :
    (Shift p u).val x y z = shift p (u.val x y z) := by
  cases p <;> norm_num [Shift,shift,penalty,R.val_div _ _ (by decide : 0 < 40),
    R.val_div _ _ (by decide : 0 < 80),R.val_div _ _ (by decide : 0<20), R.val_div _ _ (by decide : 0 < 347)]
  ring

def Alloc (p : Edge) (u : EdgePoint) :=
  encodeCheb (coefH p) u.v - scl (ep p) - scl scaleMu * Shift p u.u -
  (Kernel (ends p).1 p p u u (R.nat 1) + Kernel (ends p).2 p p u u (R.nat 1)) -
  R.nat 2 * Z (ends p).1 (ends p).2 u.u

theorem alloc_val {p : Edge} {u : EdgePoint} {x y z : ℝ} (hu : valid p u x y z) :
    (Alloc p u).val x y z = allocated p (u.u.val x y z) := by
  simp only [Alloc,allocated,minor,mu,diagonal,R.val_sub,R.val_mul,R.val_add,R.val_nat,
    kernel_val _ _ hu hu,encode_val,scl_val,zval,shift_val, Nat.cast_one,Nat.cast_ofNat]
  rw [show u.v.val x y z = normal p (u.u.val x y z) from hu]

def Weight (a : Kind → ℕ) (f : Kind → R) :=
  R.nat (a SSD)*f SSD + R.nat (a SXX)*f SXX + R.nat (a DXX)*f DXX +
  R.nat (a XXY)*f XXY + R.nat (a YYY)*f YYY

def Shared (p : Edge) (t : Kind) (u : EdgePoint) :=
  if t = residualKind p then
    R.divide (Alloc p u - Weight (multiplicity p) (fun k => encodeCheb (extra p k) u.v))
      (multiplicity p t)
  else encodeCheb (extra p t) u.v

theorem share_val {p : Edge} (t : Kind) {u : EdgePoint} {x y z : ℝ} (hu : valid p u x y z) :
    (Shared p t u).val x y z = share p t (u.u.val x y z) := by
  by_cases e : t = residualKind p
  · have h : 0 < multiplicity p t := by rw [e]; cases p <;> decide
    simp only [Shared,share,if_pos e,R.val_div _ _ h,R.val_sub,alloc_val hu,
      Weight, weighted5, R.val_add,R.val_mul,R.val_nat,encode_val,spare,
      show u.v.val x y z = normal p (u.u.val x y z) from hu]
  · simp only [Shared,share,if_neg e,encode_val,spare,
      show u.v.val x y z = normal p (u.u.val x y z) from hu]

def Alpha (p : Edge) (a : Site) :=
  R.sum (fun j => scl |(st p a).getD j 0|) (st p a).length

theorem alpha_val (p : Edge) (a : Site) (x y z : ℝ) :
    (Alpha p a).val x y z = stBound p a := by
  simp [Alpha,stBound,scl_val,scaled,abs_div]

def Loss (a : Site) (p q : Edge) (u v : EdgePoint) (t : R) :=
  (t-u.u*v.u) * encodeCheb (st p a) u.v * encodeCheb (coefQ q) v.v -
  Alpha p a * scl (er q)

theorem loss_val (a : Site) {p q : Edge} {u v : EdgePoint} (t : R) {x y z : ℝ}
    (hu : valid p u x y z) (hv : valid q v x y z) :
    (Loss a p q u v t).val x y z = loss a p q (u.u.val x y z) (v.u.val x y z) (t.val x y z) := by
  simp only [Loss, loss, R.val_mul,R.val_sub, encode_val,alpha_val, scl_val, mult, approx,
    show u.v.val x y z = _ from hu, show v.v.val x y z = _ from hv]

def Per (a : Site) (p q : Edge) (u v : EdgePoint) (t : R) :=
  -(R.nat 2) * Kernel a p q u v t + Loss a p q u v t + Loss a q p v u t

theorem per_val (a : Site) {p q : Edge} {u v : EdgePoint} (t : R) {x y z : ℝ}
    (hu : valid p u x y z) (hv : valid q v x y z) :
    (Per a p q u v t).val x y z = perRoot a p q (u.u.val x y z) (v.u.val x y z) (t.val x y z) := by
  simp only [Per, perRoot,R.val_add,R.val_mul,R.val_neg,R.val_nat,Nat.cast_ofNat,
    kernel_val a t hu hv,loss_val a t hu hv,loss_val a t hv hu]

def score (e : Kind) := scl (scaleC e) - R.divide (R.nat (lossNum e)) (lossDen e)

theorem score_val (e : Kind) (x y z : ℝ) : (score e).val x y z = scores e := by
  have h : 0 < lossDen e := by cases e <;> decide
  rw [score,R.val_sub,scl_val,R.val_div _ _ h,R.val_nat,scores]

def triple (e : Kind) :=
  let (p,q,r) := tags e
  let (a,b,c) := sites e
  let u := point p (R.onevar 0)
  let v := point q (R.onevar 1)
  let t := point r (R.onevar 2)
  Shared p e u + Shared q e v + Shared r e t - score e +
    Per a p q u v t.u + Per b q r v t u.u + Per c r p t u v.u

theorem triple_val (e : Kind) (x y z : ℝ) :
    (triple e).val x y z =
    slack e (T20.Bern.arg (span (tags e).1) x) (T20.Bern.arg (span (tags e).2.1) y)
      (T20.Bern.arg (span (tags e).2.2) z) := by
  simp only [triple,slack,R.val_add,R.val_sub,score_val,share_val _ (point_ok _ _ x y z),
    per_val _ _ (point_ok _ _ x y z) (point_ok _ _ x y z),point_u,R.val_var]
  rfl

theorem verified (e : Kind) {P : CAP.Bernstein.Params} {A d : ℕ}
    (hd : 0 < d) (h : (triple e).agreesR P A d = true)
    (hg : T20.Bern.GramValid P A (span (tags e).1) (span (tags e).2.1) (span (tags e).2.2)) :
    SlackOK e := by
  intro Y ha i j k hi hj hk
  have hs := (div_nonneg (hg Y ha i j k hi hj hk) (Nat.cast_nonneg d)).trans_eq
    (R.agreesR_sound hd h _ _ _).symm
  simpa only [triple_val,(Bern.Span.param (width_pos _) hi).2,
    (Bern.Span.param (width_pos _) hj).2,(Bern.Span.param (width_pos _) hk).2] using hs

end T20.Crossing.Code

