import T20.RefPrice.Extra
namespace T20.ReferenceStage.Price
open T20.Chamber T20.Chamber.Price T20.Chamber.Price.Circuit
open T20.Crossing (R)
open Finset CaseGeometry Octa.Accounting
noncomputable section
theorem adjusted_pair {D : Matrices} {W : Certificate} {p : PairId}
    {q : Task} {degree width : ℕ} (h : exactPair D W q p degree width = true) {Y : Config} (hy : admissible Y) :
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
  have eq := erase h x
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

theorem checked_pairs {D : Matrices} {W : Certificate} {q : Task}
    (h : ∀ p,∃ n bits, exactPair D W q p n bits=true) : pairs q W D := by
  intro Y hy p
  obtain ⟨_,_,ok⟩ := h p
  exact adjusted_pair ok hy
#print axioms checked_pairs
end
end T20.ReferenceStage.Price
