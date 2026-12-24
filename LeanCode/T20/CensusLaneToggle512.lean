import T20.CensusLaneArithmetic512
namespace T20.PackedCensus.Lanes512
open CAP T20.CensusAssociation
noncomputable section
set_option exponentiation.threshold 4000
private theorem shift_lt {x a d : Nat} (h : x<2^a) (b : a+d≤512) : x<<<d<2^512 := by
  rw [Nat.shiftLeft_eq]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)).trans_le
    ((Nat.pow_add 2 a d).symm.le.trans (Nat.pow_le_pow_right (by decide) b))

theorem ptoggle {n d : Nat} {f m : Nat → Nat} (hd : d ≤ 512) (hf : Fits n f)
    (hm : ∀ i<n, m i<2^(512-d)) :
    Net.toggle (pack n f) (pack n m) d = pack n (fun i => Net.toggle (f i) (m i) d) := by
  let delta (i : Nat) := (f i ^^^ (f i >>> d)) &&& m i
  have hm' : Fits n m := fun i hi => (hm i hi).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have bound (i) (hi : i<n) : delta i<2^(512-d) := Nat.and_le_right.trans_lt (hm i hi)
  have hdel : Fits n delta := fun i hi => Nat.and_le_right.trans_lt (hm' i hi)
  have e : ((pack n f ^^^ (pack n f >>> d)) &&& pack n m) = pack n delta := by
    rw [Nat.and_xor_distrib_right,CAP.packSum_and _ _ _ _ hf hm',pmasked hf hm' hm,
      pxor (fun i hi => Nat.and_le_right.trans_lt (hm' i hi)) (fun i hi => Nat.and_le_right.trans_lt (hm' i hi))]
    apply CAP.packSum_congr
    intro i _
    exact Nat.and_xor_distrib_right.symm
  simp only [Net.toggle,force_apply]
  rw [e,pxor hf hdel,pshift,pxor (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hdel i hi))
    (fun i hi => shift_lt (bound i hi) (by omega))]

def Narrow (n : Nat) (f : Nat → Nat) := ∀ i<n, f i<2^24
theorem narrow_fits {n f} (h : Narrow n f) : Fits n f :=
  fun i hi => (h i hi).trans_le (by decide : 2^24≤(2:Nat)^512)
theorem small_move (x s mask : Nat) (hm : mask<2^24) : moveBits 1 x s mask<2^24 := by
  unfold moveBits; rw [Nat.one_mul]; exact Nat.and_le_right.trans_lt hm

theorem pmove {n s mx : Nat} {f : Nat → Nat} (hf : Narrow n f) (hs : s≤8) (small : mx<2^24) :
    moveBits (units n) (pack n f) s mx = pack n (fun i => moveBits 1 (f i) s mx) := by
  simp only [moveBits,Nat.one_mul,uniform,pshift,
    por (narrow_fits hf) (fun i hi => shift_lt (a:=24) (d:=s) (hf i hi) (by omega))]
  exact CAP.packSum_and _ _ _ _ (fun i hi => Nat.or_lt_two_pow ((narrow_fits hf) i hi)
    (shift_lt (a:=24) (d:=s) (hf i hi) (by omega))) (fun _ _ => small.trans_le (by decide : 2^24≤(2:Nat)^512))

theorem pspread {n d : Nat} {f : Nat → Nat} (hf : Narrow n f) :
    spreadCodes (units n) d (pack n f) = pack n (fun j => spreadCodes 1 d (f j)) := by
  simp only [spreadCodes,force_apply]
  split_ifs with high mid low
  all_goals first | rfl | skip
  all_goals rw [pmove hf (by decide) (by decide)]
  all_goals rw [pmove (fun _ _ => small_move _ _ _ (by decide)) (by decide) (by decide)]
  all_goals first | rfl | skip
  all_goals rw [pmove (fun _ _ => small_move _ _ _ (by decide)) (by decide) (by decide)]
  all_goals first | rfl | skip
  all_goals rw [pmove (fun _ _ => small_move _ _ _ (by decide)) (by decide) (by decide)]
end
end T20.PackedCensus.Lanes512
