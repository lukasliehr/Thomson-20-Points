import CAP.Core.PackedMul
import T20.OctaPhysical

namespace T20.FactorDot
open CAP Finset
noncomputable section

def lane (x i : Nat) := slot 32 x i
def widened (n x : Nat) := packSum 80 n fun i => lane x i
def reversed (n y : Nat) := packSum 80 n fun i => lane y (n-1-i)
def total (n x : Nat) := ∑ i ∈ range n,lane x i
def packedDot (n forward back leftSum rightSum : Nat) : ℤ :=
  (slot 80 (forward*back) (n-1):ℤ) - (2^31:ℤ) * (leftSum+rightSum) + (n:ℤ)*2^62

theorem dot_sound {n x y : Nat} (hn : 0<n) (hmax : n≤96) :
    packedDot n (widened n x) (reversed n y) (total n x) (total n y) =
      ∑ i ∈ range n, Octa.sdig 32 x i * Octa.sdig 32 y i := by
  have hw : n*2^64 ≤ 2^80 := by omega
  have hg := slot_mul_packSum 80 n (lane x) (fun j => lane y (n-1-j)) (2^64) hn (by decide) hw
    (fun i j _ _ => by
      have a := slot_lt 32 x i
      have b := slot_lt 32 y (n-1-j)
      exact (show lane x i*lane y (n-1-j) < 2^32*2^32 from
        (Nat.mul_le_mul_left _ b.le).trans_lt (Nat.mul_lt_mul_of_pos_right a (by decide))).trans_le (by decide))
  have rev : ∀ i ∈ range n, n-1-(n-1-i)=i := by intro i hi; have := mem_range.mp hi; omega
  unfold packedDot widened reversed
  rw [hg]
  have sums : (∑ i ∈ range n,lane x i*lane y (n-1-(n-1-i))) = ∑ i ∈ range n,lane x i*lane y i :=
    sum_congr rfl fun i hi => by rw [rev i hi]
  rw [sums]
  have eq (a b : Nat) : ((a:ℤ)-2^31)*((b:ℤ)-2^31) =
      (a:ℤ)*b - 2^31*((a:ℤ)+b) + 2^62 := by ring
  change _ = ∑ i ∈ range n, ((lane x i:ℤ)-2^31)*((lane y i:ℤ)-2^31)
  simp_rw [eq]
  simp only [total,Nat.cast_sum,Int.natCast_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_const,card_range,nsmul_eq_mul]
end
end T20.FactorDot
