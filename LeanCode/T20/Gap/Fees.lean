import T20.Gap.Coordinates
namespace T20.Gap.Marked
noncomputable section
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val horner_val)
open T20.GapOrdinary T20.Separation.Poly Finset

def feeCode (w : Witness) (t : R) := sigma 16 fun m =>
  if m.val < w.force.length+1 then feeR w m t else R.nat 0

theorem feeCode_val (w : Witness) (t : R) (x y z : ℝ) :
    (feeCode w t).val x y z = ∑ m, fee w m (t.val x y z) := by
  rw [feeCode,sigma_val]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [fee_val]
  · have vanish (q : ℕ) : marker w (block w m) m q = 0 := by
      funext k
      simp [marker,hm]
    simp [fee,vanish,J,pairing]

/-- A univariate table allows the fee to be used in the highest Kronecker slot. -/
def payBox : CAP.Bernstein.Params :=
  ⟨28,3072,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩
def feeOK (w : Witness) (u : Radial.Table) :=
  signedCheck payBox 0 0 (feeCode w (R.onevar 0)-u.eval (R.onevar 0)).num

theorem feeOK_val {w : Witness} {u : Radial.Table} (h : feeOK w u=true)
    (t : R) (x y z : ℝ) :
    (u.eval t).val x y z = ∑ m, fee w m (t.val x y z) := by
  let s := t.val x y z
  let r := feeCode w (R.onevar 0)-u.eval (R.onevar 0)
  have eq : r.val s 0 0 = 0 := by
    have a := T20.Separation.Poly.check_sound (signed_sound h) s 0 0
    change r.num.value s 0 0 = _ at a
    rw [R.val,a]
    simp
  unfold r at eq
  rw [R.val_sub,sub_eq_zero,feeCode_val] at eq
  simpa only [Radial.Table.eval,R.val_div _ _ u.pos,horner_val,R.val_var,
    Matrix.cons_val_zero,s] using eq.symm

def gains (w : Witness) (t a b : R) := sigma 16 fun m =>
  if m.val < w.force.length+1 then reR w m t a b else R.nat 0

theorem gains_val {w : Witness} (hw : w ∈ witnesses) (t a b : R) (x y z v : ℝ) :
    (gains w t a b).val x y z = ∑ m, gain w m (t.val x y z) (a.val x y z) (b.val x y z) v := by
  rw [gains,sigma_val]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · exact re_val hw _ _ _ _ _ _ _ v
  · have vanish (q : ℕ) : marker w (block w m) m q = 0 := by
      funext k
      simp [marker,hm]
    simp [gain,vanish,J,pairing]

#print axioms feeOK_val
#print axioms gains_val
end
end T20.Gap.Marked
