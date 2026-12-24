import CAP.Core.PackedMul
import T20.OctaPhysical

namespace T20.Chamber.Dot
open CAP Finset
noncomputable section

def lane (x i : Nat) := slot 64 x i
def widened (n x : Nat) := packSum 144 n fun i => lane x i
def reversed (n y : Nat) := packSum 144 n fun i => lane y (n-1-i)
def total (n x : Nat) := ∑ i ∈ range n,lane x i
def packedDot (n forward back leftSum rightSum : Nat) : ℤ :=
  (slot 144 (forward*back) (n-1):ℤ) - (2^63:ℤ) * (leftSum+rightSum) + (n:ℤ)*2^126

theorem dot_sound {n x y : Nat} (hn : 0<n) (hmax : n≤96) :
    packedDot n (widened n x) (reversed n y) (total n x) (total n y) =
      ∑ i ∈ range n, Octa.sdig 64 x i * Octa.sdig 64 y i := by
  have hw : n*2^128 ≤ 2^144 := by omega
  have hg := slot_mul_packSum 144 n (lane x) (fun j => lane y (n-1-j)) (2^128) hn (by decide) hw
    (fun i j _ _ => by
      have a := slot_lt 64 x i
      have b := slot_lt 64 y (n-1-j)
      exact (show lane x i*lane y (n-1-j) < 2^64*2^64 from
        (Nat.mul_le_mul_left _ b.le).trans_lt (Nat.mul_lt_mul_of_pos_right a (by decide))).trans_le (by decide))
  have rev : ∀ i ∈ range n, n-1-(n-1-i)=i := by intro i hi; have := mem_range.mp hi; omega
  unfold packedDot widened reversed
  rw [hg]
  have sums : (∑ i ∈ range n,lane x i*lane y (n-1-(n-1-i))) = ∑ i ∈ range n,lane x i*lane y i :=
    sum_congr rfl fun i hi => by rw [rev i hi]
  rw [sums]
  have eq (a b : Nat) : ((a:ℤ)-2^63)*((b:ℤ)-2^63) =
      (a:ℤ)*b - 2^63*((a:ℤ)+b) + 2^126 := by ring
  change _ = ∑ i ∈ range n, ((lane x i:ℤ)-2^63)*((lane y i:ℤ)-2^63)
  simp_rw [eq]
  simp only [total,Nat.cast_sum,Int.natCast_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_const,card_range,nsmul_eq_mul]
structure Prepared where
  fwd : Nat
  rev : Nat
  sum : Nat
  dots : Nat
  deriving Inhabited

def rowOK (n x : Nat) (p : Prepared) := n > 0 && n ≤ 96 &&
  p.fwd == widened n x && p.rev == reversed n x && p.sum == total n x

def proposed (P : Array Prepared) (i j : Nat) : ℤ := Octa.sdig 144 P[i]!.dots j

def cellOK (P : Array Prepared) (n i j : Nat) :=
  proposed P i j == packedDot n P[i]!.fwd P[j]!.rev P[i]!.sum P[j]!.sum

def check (A : Array Nat) (n : Nat) (P : Array Prepared) :=
  A.size == P.size && (List.range A.size).all fun i =>
    rowOK n A[i]! P[i]! && (List.range A.size).all fun j => cellOK P n i j

theorem check_sound {A P n} (h : check A n P=true) (i j : Nat) (hi : i<A.size) (hj : j<A.size) :
    proposed P i j = ∑ c ∈ range n,Octa.sdig 64 A[i]! c * Octa.sdig 64 A[j]! c := by
  have br := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨r1,cells⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp br i (List.mem_range.mpr hi))
  have r2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp br j (List.mem_range.mpr hj))).1
  simp only [rowOK,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at r1 r2
  have ok := beq_iff_eq.mp (List.all_eq_true.mp cells j (List.mem_range.mpr hj))
  rw [ok,r1.1.1.2,r2.1.2,r1.2,r2.2]
  exact dot_sound r1.1.1.1.1 r1.1.1.1.2

#print axioms check_sound
end
end T20.Chamber.Dot
