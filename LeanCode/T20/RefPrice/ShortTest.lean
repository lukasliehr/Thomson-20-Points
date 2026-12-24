import T20.RefPrice.ShortBase
namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Crossing (R)
open T20.Chamber.Price.Circuit

def shortEquation (B : Bank) (D : Matrices) (W : Certificate) (q : Task) (p : PairId) :=
  let (i,j) := endpoints p
  let x := R.onevar 0
  let t := interval (W.single p) x
  evalQ x (W.single p).data.K + adjustment q (group p) t -
    (sharing D p i j x + shortBase B i j t + shortBase B j i t + spherical D i j t)

def shortTest (B : Bank) (D : Matrices) (W : Certificate) (q : Task) (p : PairId) (n width : ℕ) :=
  Separation.Poly.signedCheck (Tri.cube n width) 0 0 (shortEquation B D W q p).num

theorem short_zero {B D W q p n width} (ok : B.Valid D) (h : Centered D)
    (test : shortTest B D W q p n width = true) (x : ℝ) :
    (equation D W q p).val x 0 0 = 0 := by
  have zero := Separation.Poly.check_sound (Separation.Poly.signed_sound test) x 0 0
  have e : (shortEquation B D W q p).val x 0 0 = 0 := by
    rw [R.val,zero]
    simp
  simp only [shortEquation,R.val_sub,R.val_add,short_at ok h] at e
  simpa only [equation,R.val_sub,R.val_add] using e

open Octa.Accounting
theorem short_local {B : Bank} {D : Matrices} {W : Certificate} {p : PairId}
    {q : Task} {degree width : ℕ} (ok : B.Valid D) (cent : Centered D) (h : shortTest B D W q p degree width = true) {Y : Config} (hy : admissible Y) :
    predicted W Y p + adjust q (group p) (raw Y p) = (D.factors W Y).two Y p := by
  let i := (endpoints p).1
  let j := (endpoints p).2
  let x := W.argument Y p
  let t := interval (W.single p) (R.onevar 0)
  have lt : i < j := (forward p).1
  have r : label i j=p := (forward p).2
  have f : (R.onevar 0).val x 0 0 = Matrices.axis W Y i j := by
    rw [Matrices.axis,min_eq_left lt.le,max_eq_right lt.le,r,R.val_var];rfl
  have g : (R.onevar 0).val x 0 0 = Matrices.axis W Y j i := by
    rw [Matrices.axis,min_eq_right lt.le,max_eq_left lt.le,r,R.val_var];rfl
  have tv : t.val x 0 0 = product Y i j := interval_val _ _
  have tv' : t.val x 0 0 = product Y j i := tv.trans (real_inner_comm ..)
  have eq := short_zero ok cent h x
  change (evalQ (R.onevar 0) (W.single p).data.K + adjustment q (group p) t -
    (sharing D p i j (R.onevar 0) + baseR D i j (R.onevar 0) t +
    baseR D j i (R.onevar 0) t + spherical D i j t)).val x 0 0 = 0 at eq
  rw [R.val_sub,sub_eq_zero,R.val_add,R.val_add,R.val_add,R.val_add,
      base_value D W hy lt.ne _ _ _ f tv,base_value D W hy lt.ne' _ _ _ g tv',
      zonal_val D W Y i j t x tv] at eq
  have sh : (sharing D p i j (R.onevar 0)).val x 0 0 = ∑ k,(D.factors W Y).sh i j k :=
    share_val D W Y p
  rw [sh,evalQ_val,R.val_var,adjustment_at,tv] at eq
  change predicted W Y p + adjust q (group p) (raw Y p) = _ at eq
  rw [eq]
  change _ = (∑ k,(D.factors W Y).sh i j k) + onPair ((D.factors W Y).root Y) p +
    ((D.factors W Y).zone Y i j + (D.factors W Y).zone Y j i)
  have part : onPair ((D.factors W Y).root Y) p =
      ∑ k : Fin 6,(D.factors W Y).root Y (Octa.Order.repeated i j k) := rfl
  rw [part,Fin.sum_univ_six]
  simp [Octa.Order.repeated]
  <;> ring

theorem short_pairs {B : Bank} {D : Matrices} {W : Certificate} {q : Task}
    (ok : B.Valid D) (cent : Centered D)
    (t : ∀ p, ∃ n width, shortTest B D W q p n width=true) : pairs q W D := by
  intro Y hy p
  obtain ⟨n,width,test⟩ := t p
  exact short_local ok cent test hy
#print axioms short_pairs
end
end T20.ReferenceStage.Price
