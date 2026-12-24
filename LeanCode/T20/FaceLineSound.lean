import T20.FaceLeaf0Lines
namespace T20.FaceLeaf0
open Finset
noncomputable section

def slopeCharge (g : Nat → ℤ) (k : Nat) := (6*g k - ((6-k:Nat):ℤ)*g 0 - (k:ℤ)*g 6)/6
def shift6 (g : Nat → ℤ) := min (min (min (min (min 0 (slopeCharge g 1)) (slopeCharge g 2)) (slopeCharge g 3)) (slopeCharge g 4)) (slopeCharge g 5)

private theorem corner_cut (g : Nat → ℤ) (k : Fin 7) :
    ((6-k.val:Nat):ℤ)*(g 0+shift6 g) + (k.val:ℤ)*(g 6+shift6 g) ≤ 6*g k.val := by
  fin_cases k <;> simp only [Fin.mk_one,Fin.val_mk] <;> norm_num [shift6,slopeCharge] <;> omega

theorem line_at_control (f : Facet) (a : Axis) (x : Knot) (hc : certLines f) (k : Fin 7) :
    ((6-k.val:Nat):ℤ)*line f a x false + (k.val:ℤ)*line f a x true ≤ 6*bern f a x k := by
  rw [(hc a x).2 false,(hc a x).2 true]
  exact corner_cut (bern f a x) k

theorem affine_lower (f : Facet) (a : Axis) (x : Knot) (hc : certLines f)
    (w : Fin 7 → ℝ) (t : ℝ) (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k,w k = 1)
    (ht : ∑ k,w k*(k.val:ℝ) = 6*t) :
    (1-t)*(line f a x false:ℝ) + t*(line f a x true:ℝ) ≤ ∑ k,w k*(bern f a x k:ℝ) := by
  have cut (k : Fin 7) : (6-(k.val:ℝ))*(line f a x false:ℝ) + (k.val:ℝ)*(line f a x true:ℝ) ≤ 6*(bern f a x k:ℝ) := by
    have h : (k.val:ℤ) ≤ 6 := by have := k.isLt; omega
    have e := line_at_control f a x hc k
    rw [Nat.cast_sub (by omega : k.val ≤ 6)] at e
    exact_mod_cast e
  have sum := sum_le_sum (s := (univ : Finset (Fin 7))) fun k _ => mul_le_mul_of_nonneg_left (cut k) (hw k)
  simp only [mul_add,← mul_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,ht,h1,one_mul] at sum
  calc
    _ ≤ (∑ k,w k * 6 * (bern f a x k:ℝ))/6 := by linarith only [sum]
    _ = _ := by rw [sum_div]; exact sum_congr rfl fun k _ => by ring
#print axioms affine_lower
end
end T20.FaceLeaf0
