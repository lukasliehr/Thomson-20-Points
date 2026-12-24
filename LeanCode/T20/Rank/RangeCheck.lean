import T20.Rank.RadialVerified
import T20.PairBounds
namespace T20.Rank.Radial
open Finset
noncomputable section
def cols : Fin 7 → Nat := ![fileSlice% "work/rank/prices/columns.bin" 0 59330,
 fileSlice% "work/rank/prices/columns.bin" 59330 59330,fileSlice% "work/rank/prices/columns.bin" 118660 59330,
 fileSlice% "work/rank/prices/columns.bin" 177990 59330,fileSlice% "work/rank/prices/columns.bin" 237320 59330,
 fileSlice% "work/rank/prices/columns.bin" 296650 59330,fileSlice% "work/rank/prices/columns.bin" 355980 59330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem widths : ∀ l : Fin 7, Pair.columnOK 5933 (cols l)=true := by decide +kernel

def Bind (s : Fin 47) : Prop := ∀ j : Fin (min 128 (5933-128*s.val)), ∀ l : Fin 7,
    (CAP.slot 80 (cols l) (128*s.val+j.val):ℤ)-(Pair.bias:ℤ)=word s j.val l.val
noncomputable instance (s) : Decidable (Bind s) := by unfold Bind; infer_instance

def subcol (a n col : Nat) := (col >>> (80*a)) &&& ((1 <<< (80*n))-1)
private theorem size_sub (a n col : Nat) : subcol a n col < 2^(80*n) := by
  have h : subcol a n col ≤ (1 <<< (80*n))-1 := Nat.and_le_right
  rw [Nat.one_shiftLeft] at h; exact h.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
private theorem slot_sub (a n col j : Nat) (hj : j<n) : CAP.slot 80 (subcol a n col) j = CAP.slot 80 col (a+j) := by
  unfold subcol; rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    CAP.slot_mod _ _ _ _ hj,CAP.slot_div]

def feeRaw (g : Fin 7 → ℤ) (fee : ℤ) := fee*262144+12*2^26+(rate g+1)/2 - ∑ l,min 0 (g l)
def booked (a b : Nat) (g : Fin 7 → ℤ) (fee : ℤ) : Bool :=
  let n := b+1-a
  (∑ l, |g l|) ≤ 2^34 && |feeRaw g fee| ≤ 2^63 &&
  Pair.maskOK n (Pair.encoded n (fun l => subcol a n (cols l)) g 0 (feeRaw g fee))

private theorem digits_sum (a n j : Nat) (g : Fin 7 → ℤ) (mag : (∑ l, |g l|) ≤ 2^34)
    (hj : j<n) (hi : a+j<5933) : |Pair.linearValue (fun l => subcol a n (cols l)) g 0 j| ≤ 2^66 := by
  let v := fun l => (CAP.slot 80 (cols l) (a+j):ℤ)-(Pair.bias:ℤ)
  have bound (l) : |v l| ≤ 2^29 := by
    have h := (Pair.columnDigits (widths l)).2 (a+j) hi
    dsimp [v,Pair.bias]; apply abs_le.mpr; norm_num at h ⊢; omega
  have eq : Pair.linearValue (fun l => subcol a n (cols l)) g 0 j = ∑ l,g l*v l := by
    simp only [Pair.linearValue,add_zero,v,slot_sub _ _ _ _ hj,mul_sub,sum_sub_distrib,← sum_mul]; ring
  rw [eq]
  calc
    _ ≤ ∑ l, |g l*v l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |g l| * 2^29 := sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
    _ ≤ 2^34*2^29 := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right mag (by norm_num)
    _ ≤ _ := by norm_num

theorem checked_interval {g : Fin 7 → ℤ} (g0 : 0≤g 0) (a b : Fin 5933) (fee : ℤ) (t : ℝ)
    (lo : point a ≤ t) (hi : t ≤ point b)
    (bind : ∀ i l, (CAP.slot 80 (cols l) i.val:ℤ)-(Pair.bias:ℤ)=sample i l)
    (ok : booked a b g fee=true) :
    (fee*262144+12*2^26:ℤ) ≤ (2^26:ℝ)*price g t := by
  let n := b.val+1-a.val
  have frame := Bool.and_eq_true_iff.mp ok
  have small := Bool.and_eq_true_iff.mp frame.1
  have rows := Pair.linearLower n (fun l => subcol a n (cols l)) g 0 (feeRaw g fee)
    (fun l => size_sub _ _ _) (fun j hj => digits_sum _ _ _ _ (of_decide_eq_true small.1) hj (by dsimp [n] at hj; omega))
    (of_decide_eq_true small.2) frame.2
  apply interval_price g g0 a b _ t ⟨lo,hi⟩
  intro i ia ib
  let j := i.val-a.val
  have eq : a.val+j=i.val := Nat.add_sub_of_le ia
  have hj : j<n := by dsimp [j,n]; have : i.val ≤ b.val := ib; have : a.val ≤ i.val := ia; omega
  have atj := rows j hj
  have e : Pair.linearValue (fun l => subcol a n (cols l)) g 0 j = ∑ l,g l*sample i l := by
    simp only [Pair.linearValue,add_zero,slot_sub _ _ _ _ hj,eq,← fun l => bind i l,mul_sub,sum_sub_distrib,← sum_mul]; ring
  rw [e] at atj
  unfold paidRow feeRaw at *; linarith only [atj]
#print axioms checked_interval
end
end T20.Rank.Radial
