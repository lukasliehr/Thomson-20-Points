import T20.FaceLeaf0Book
import T20.FaceLegBound
import T20.PairAccounting
namespace T20.FaceLeaf0
open Finset Pair.Accounting
noncomputable section

theorem total_real (f : Nat → ℤ) (n : Nat) : (FacePilot.total f n:ℝ) = ∑ a : Fin n, (f a.val:ℝ) := by
  induction n with
  | zero => simp [FacePilot.total]
  | succ n ih => rw [FacePilot.total,Int.cast_add,ih,Fin.sum_univ_castSucc]; rfl

def firstV (h : Fin 190) : Fin 20 := ⟨Pair.firstLabel h,(Pair.endpoint_full h).1.trans (Pair.endpoint_full h).2.1⟩
def secondV (h : Fin 190) : Fin 20 := ⟨Pair.secondLabel h,(Pair.endpoint_full h).2.1⟩
def faceFactor (l : Fin 6) (a : Fin (rowRank l)) (i : Fin 20) : ℝ :=
  (X ((rowOff l+a.val)*20+i.val):ℝ)/2^21

private theorem ranks_match (l : Fin 6) : FacePilot.ranks.getD l.val 0 = rowOff l ∧
    FacePilot.ranks.getD (l.val+1) 0-FacePilot.ranks.getD l.val 0 = rowRank l := by fin_cases l <;> decide

theorem gram_rounding (h : Fin 190) (l : Fin 6) :
    (coeff h l.succ:ℝ) ≤ Harmonic.gram (faceFactor l) (firstV h) (secondV h) * 2^28 ∧
    Harmonic.gram (faceFactor l) (firstV h) (secondV h) * 2^28 < (coeff h l.succ:ℝ)+1 := by
  let f := fun a => X ((rowOff l+a)*20+(firstV h).val)*X ((rowOff l+a)*20+(secondV h).val)
  have book : coeff h l.succ = FacePilot.total f (rowRank l) / 16384 := by
    rw [(grams h).1]; simp only [gram,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,ranks_match l,(classes h).1]
    rw [show FacePilot.ranks.getD (l.val+1) 0-rowOff l = rowRank l by rw [← (ranks_match l).1]; exact (ranks_match l).2]
    rfl
  have scale : Harmonic.gram (faceFactor l) (firstV h) (secondV h) * 2^28 = (FacePilot.total f (rowRank l):ℝ)/16384 := by
    rw [total_real,Harmonic.gram,sum_mul,sum_div]
    apply sum_congr rfl; intro a _
    dsimp [faceFactor,f]; push_cast; ring
  rw [book,scale]
  let p := FacePilot.total f (rowRank l)
  have lo : p / 16384 * 16384 ≤ p := Int.ediv_mul_le _ (by decide)
  have hi : p < (p / 16384 + 1)*16384 := by omega
  constructor
  · exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast lo)
  · exact (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast hi)

theorem amortize_gram (Y : Config) (hy : admissible Y) (h : Fin 190) (l : Fin 6) :
    (coeff h l.succ:ℝ)*(-2*Harmonic.leg (l.val+1) (Harmonic.dot3 (Y (firstV h)) (Y (secondV h))))-2 ≤
      (Harmonic.gram (faceFactor l) (firstV h) (secondV h)*2^28) *
       (-2*Harmonic.leg (l.val+1) (Harmonic.dot3 (Y (firstV h)) (Y (secondV h)))) := by
  have leg := (abs_le.mp (Harmonic.leg_abs hy (firstV h) (secondV h) (l.val+1) (by have := l.isLt; omega))).2
  have hq := gram_rounding h l
  have useful := mul_le_mul_of_nonneg_left leg (sub_nonneg.mpr hq.1)
  nlinarith only [useful,hq.2]
#print axioms amortize_gram
end
end T20.FaceLeaf0
