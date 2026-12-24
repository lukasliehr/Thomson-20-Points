import T20.Gap.Bonus
import T20.GapOrdinary.Program
noncomputable section
namespace T20.Gap.Marked
open T20.Crossing (R)
open T20.GapOrdinary

/-- Cubed chord factors clear all three force denominators. -/
theorem clearOpening {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    (r*s*c)^3 * aperture (productAt c) (productAt r) (productAt s) =
    (productAt s-productAt c*productAt r)*(s*c)^3 +
    (productAt r-productAt c*productAt s)*(r*c)^3 +
    (1+productAt c)*c^2*(r*s)^3/18 := by
  rw [aperture,invChord r hr,invChord s hs,invChord c hc]
  field_simp

def correction (w : Witness) (r s c : R) :=
  let a := prodR r
  let b := prodR s
  let t := prodR c
  let opening := (b-t*a)*(s*c)^3 + (a-t*b)*(r*c)^3 +
    ((R.nat 1+t)*c^2*(r*s)^3).divide 18
  let fix := (R.nat 1140*s52 w.tau).divide 18 + (bonusR w t a b + bonusR w t b a)
  (r*s*c)^3*fix + s52 w.opening * opening

theorem correction_val {w : Witness} (hw : w ∈ witnesses) (r s c : R) (x y z v : ℝ)
    (hr : 0 < r.val x y z) (hs : 0 < s.val x y z) (hc : 0 < c.val x y z) :
    (correction w r s c).val x y z =
      (r.val x y z * s.val x y z * c.val x y z)^3 *
      (marked w (productAt (c.val x y z)) (productAt (r.val x y z)) (productAt (s.val x y z)) v -
      slack w (productAt (r.val x y z)) (productAt (s.val x y z)) (productAt (c.val x y z))) := by
  simp only [correction, R.val_add,R.val_mul,R.val_sub,R.val_pow,R.val_nat,
    R.val_div _ _ (by decide : 0 < 18),Nat.cast_ofNat,Nat.cast_one,
    bonus_val hw _ _ _ _ _ _ v,prod_val,s52_val]
  rw [← clearOpening hr hs hc,marked,symmetric w (productAt (c.val x y z)),τ]
  ring

/-- An existing unmarked polynomial can be shared by both adjacent ranges. -/
def Unmarked (w : Witness) (r s c p : R) := ∀ x y z : ℝ,
  0 < r.val x y z → 0 < s.val x y z → 0 < c.val x y z →
  p.val x y z = (r.val x y z*s.val x y z*c.val x y z)^3 *
    slack w (productAt (r.val x y z)) (productAt (s.val x y z)) (productAt (c.val x y z))

theorem unmarked (w : Witness) (r s c : R) : Unmarked w r s c (program w r s c) :=
  program_val w r s c

theorem sum_val {w : Witness} (hw : w ∈ witnesses) {r s c p : R}
    (hp : Unmarked w r s c p) (x y z v : ℝ)
    (hr : 0 < r.val x y z) (hs : 0 < s.val x y z) (hc : 0 < c.val x y z) :
    (p+correction w r s c).val x y z = (r.val x y z*s.val x y z*c.val x y z)^3 *
      marked w (productAt (c.val x y z)) (productAt (r.val x y z)) (productAt (s.val x y z)) v := by
  rw [R.val_add,hp x y z hr hs hc,correction_val hw r s c x y z v hr hs hc]
  ring

#print axioms sum_val
#print axioms unmarked
end T20.Gap.Marked
