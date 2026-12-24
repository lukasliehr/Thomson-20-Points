import T20.PairBounds
import T20.PairUnit
namespace T20.Pair
open Finset

def selected (cols : Array Nat) (s : Nat) (l : Fin 7) := cols[7*s+l.val]!
def weights (a b c d e f : ℤ) : Fin 7 → ℤ := ![2^30,a,b,c,d,e,f]
def correction (a b c d e f : ℤ) := min 0 a + min 0 b + min 0 c + min 0 d + min 0 e + min 0 f

theorem sixMask_lower (n s : Nat) (cols : Array Nat) (fee a b c d e f : ℤ)
    (hc : ∀ l, columnOK n (selected cols s l) = true) (hf : |fee| ≤ 2^63)
    (ok : sixMask n cols s fee a b c d e f = true) :
    ∀ j < n, fee ≤ linearValue (selected cols s) (weights a b c d e f) (correction a b c d e f) j := by
  unfold sixMask at ok
  rcases Bool.and_eq_true_iff.mp ok with ⟨small, numeric⟩
  rw [forceInt_eq] at numeric
  have magN : 2^30+a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs+f.natAbs < 2^34 := of_decide_eq_true small
  have mag : (2:ℤ)^30+|a|+|b|+|c|+|d|+|e|+|f| < 2^34 := by
    simp only [Int.abs_eq_natAbs]; exact_mod_cast magN
  have hg : ∑ l, |weights a b c d e f l| ≤ (2:ℤ)^34 := by
    norm_num [weights, Fin.sum_univ_succ] <;> norm_num at mag <;> omega
  have lower (x : ℤ) : -|x| ≤ min 0 x := le_min (by linarith [abs_nonneg x]) (neg_abs_le x)
  have hc' : |correction a b c d e f| ≤ 2^34 := by
    unfold correction
    apply abs_le.mpr
    constructor
    · linarith [lower a,lower b,lower c,lower d,lower e,lower f]
    · linarith [min_le_left (0:ℤ) a,min_le_left (0:ℤ) b,min_le_left (0:ℤ) c,min_le_left (0:ℤ) d,min_le_left (0:ℤ) e,min_le_left (0:ℤ) f]
  have word : encoded n (selected cols s) (weights a b c d e f) (correction a b c d e f) fee =
      (2^30*(cols[7*s]!:ℤ)+a*(cols[7*s+1]!:ℤ)+b*(cols[7*s+2]!:ℤ)+c*(cols[7*s+3]!:ℤ)+d*(cols[7*s+4]!:ℤ)+e*(cols[7*s+5]!:ℤ)+f*(cols[7*s+6]!:ℤ)) +
      ((pivot:ℤ)-fee+(min 0 a+min 0 b+min 0 c+min 0 d+min 0 e+min 0 f)-(bias:ℤ)*(2^30+a+b+c+d+e+f))*(ones n:ℤ) := by
    simp [encoded,selected,weights,correction,Fin.sum_univ_succ,Nat.add_assoc] <;> ring
  apply linearLower n (selected cols s) (weights a b c d e f) (correction a b c d e f) fee
    (fun l => (columnDigits (hc l)).1) (fun j hj => rowMagnitude hj _ _ _ hc hg hc') hf
  rw [word]; exact numeric

private theorem forceNat_eq {α} (z : Nat) (k : Nat → α) : CAP.frcN z k = k z := rfl

theorem pairUnit_lower (u w i j n s : Nat) (cols : Array Nat) (fee : ℤ)
    (hc : ∀ l, columnOK n (selected cols s l) = true) (hf : |fee| ≤ 2^63)
    (ok : pairUnit u w i j n cols s fee = true) :
    let a := pairGram u w i j 9 0
    let b := pairGram u w i j 3 9
    let c := pairGram u w i j 4 12
    let d := pairGram u w i j 3 16
    let e := pairGram u w i j 2 19
    let f := pairGram u w i j 4 21
    ∀ k < n, fee ≤ linearValue (selected cols s) (weights a b c d e f) (correction a b c d e f) k := by
  apply sixMask_lower n s cols fee _ _ _ _ _ _ hc hf
  simpa only [pairUnit,forceNat_eq,forceInt_eq] using ok
#print axioms pairUnit_lower
end T20.Pair
