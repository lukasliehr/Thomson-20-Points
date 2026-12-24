import T20.Gap.Frequency
noncomputable section
namespace T20.Gap.Marked
open Crossing (R)
open Crossing.Code (sigma sigma_val)
open Finset

def bonusR (w : Witness) (t a c : R) :=
  sigma 16 fun m => if m.val < w.force.length+1 then
    reR w m t a c + R.divide (feeR w m t) 18 else R.nat 0

theorem bonus_val {w : Witness} (hw : w ∈ witnesses) (t a c : R) (x y z v : ℝ) :
    (bonusR w t a c).val x y z = bonus w (t.val x y z) (a.val x y z) (c.val x y z) v := by
  rw [bonusR,sigma_val,bonus,Finset.sum_div,←sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [R.val_add,re_val hw _ _ _ _ _ _ _ v,R.val_div _ _ (by decide : 0 < 18),fee_val,
      Nat.cast_ofNat]
  · have vanish (q : ℕ) : marker w (block w m) m q = 0 := by
      funext k
      simp [marker,hm]
    simp [gain,fee,vanish,J,pairing]

theorem symmetric (w : Witness) (t a c : ℝ) : slack w t a c = slack w a c t := by
  unfold slack
  ring

#print axioms bonus_val
end T20.Gap.Marked
