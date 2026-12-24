import T20.FaceRateShape
import CAP.Core.PackedLemmas
namespace T20.FaceRate
open Finset Routing
private theorem units_eq (n : Nat) : units 16 n = CAP.packSum 16 n (fun _ => 1) :=
  CAP.ones_eq 16 n (by decide)

private theorem slotBit (w x j k : Nat) (h : k < w) :
    (CAP.slot w x j).testBit k = x.testBit (w*j+k) := by
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [h,Nat.add_comm]

theorem flag (x : Nat) : (folds x).testBit 0 = decide (x%256≠0) := by
  have finite : ∀ i : Fin 256, (folds i.val).testBit 0 = decide (i.val≠0) := by decide +kernel
  have same : (folds x).testBit 0 = (folds (x%2^8)).testBit 0 := by
    simp only [folds,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
    norm_num <;> simp +decide
  exact same.trans (finite ⟨x%256,Nat.mod_lt _ (by decide)⟩)

theorem foldShift (x d : Nat) : (folds x) >>> d = folds (x >>> d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [folds,Nat.testBit_shiftRight,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

private theorem uSucc (n : Nat) : units 16 (n+1) = 1+65536*units 16 n := by
  rw [units_eq,units_eq,CAP.packSum_succ]; norm_num

private theorem lowFlag (x : Nat) : (((folds x)%2^16 ^^^ 1) &&& 1) = if x%256=0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i=0
  · rw [e]
    by_cases z : x%256=0 <;> simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,
      Nat.testBit_one_zero,Nat.zero_testBit,flag,z,↓reduceIte] <;> simp [z] 
  · have hi : (1:Nat).testBit i = false := Bool.eq_false_iff.mpr (fun h => e (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
    by_cases z : x%256=0 <;> simp only [Nat.testBit_and,hi,Bool.and_false,z,↓reduceIte,Nat.zero_testBit]

private theorem step (n x : Nat) : evenEmpty (n+1) x =
    (if x%256=0 then 1 else 0) + 65536*evenEmpty n (x >>> 16) := by
  have uh : units 16 (n+1)/2^16 = units 16 n := by rw [uSucc]; omega
  have ul : units 16 (n+1)%2^16 = 1 := by rw [uSucc]; omega
  have high : evenEmpty (n+1) x / 2^16 = evenEmpty n (x >>> 16) := by
    unfold evenEmpty
    rw [Nat.and_div_two_pow,Nat.xor_div_two_pow,uh,← Nat.shiftRight_eq_div_pow,foldShift]
  have low : evenEmpty (n+1) x % 2^16 = if x%256=0 then 1 else 0 := by
    simp only [evenEmpty,Nat.and_mod_two_pow,Nat.xor_mod_two_pow,ul,lowFlag]
  rw [← Nat.mod_add_div (evenEmpty (n+1) x) (2^16),high,low]; norm_num

def zeros (x n : Nat) := ∑ i ∈ range n, if bytes x i 1=0 then 1 else 0
private def evens (x n : Nat) := ∑ i ∈ range n, if bytes x (2*i) 1=0 then 1 else 0
private theorem evBound (x n : Nat) : evens x n ≤ n := by
  calc
    _ ≤ ∑ i ∈ range n, (1:Nat) := sum_le_sum fun i _ => by split <;> omega
    _ = _ := by simp
private theorem readShift (x n j : Nat) : bytes (x >>> (8*n)) j 1 = bytes x (n+j) 1 := by
  unfold bytes; rw [← Nat.shiftRight_add,Nat.mul_add]
private theorem eStep (x n : Nat) : evens x (n+1) = (if x%256=0 then 1 else 0)+evens (x >>> 16) n := by
  rw [evens,sum_range_succ',add_comm]
  change (if CAP.slot 8 x 0 = 0 then _ else _) + _ = _
  rw [CAP.slot_eq]
  simp only [Nat.mul_zero,pow_zero,Nat.div_one]
  congr 1
  unfold evens
  apply sum_congr rfl
  intro i _
  rw [show (16:Nat)=8*2 from rfl, readShift,show 2*(i+1)=2+2*i by omega]

theorem count_even (x n : Nat) (hn : n < 65535) : evenEmpty n x % 65535 = evens x n := by
  induction n generalizing x with
  | zero => simp [evenEmpty,units,evens]
  | succ n ih =>
    rw [step,eStep]
    have e := ih (x >>> 16) (by omega)
    have b := evBound (x >>> 16) n
    split <;> omega
private theorem partition (x n : Nat) : zeros x n = evens x ((n+1)/2) + evens (x >>> 8) (n/2) := by
  induction n with
  | zero => simp [zeros,evens]
  | succ n ih =>
    have last := sum_range_succ (fun i => if bytes x i 1=0 then (1:Nat) else 0) n
    change zeros x (n+1) = zeros x n + _ at last
    rw [last,ih]
    by_cases parity : n%2=0
    · have ev : (n+1+1)/2=(n+1)/2+1 := by omega
      have od : (n+1)/2=n/2 := by omega
      rw [ev,od]
      rw [show evens x (n/2+1) = evens x (n/2) + (if bytes x n 1=0 then 1 else 0) by
        unfold evens; rw [sum_range_succ,show 2*(n/2)=n by omega]]
      omega
    · have ev : (n+1+1)/2=(n+1)/2 := by omega
      have od : (n+1)/2=n/2+1 := by omega
      rw [ev,od]
      rw [show evens (x >>> 8) (n/2+1) = evens (x >>> 8) (n/2) + (if bytes x n 1=0 then 1 else 0) by
        unfold evens; rw [sum_range_succ,show (8:Nat)=8*1 from rfl,readShift,show 1+2*(n/2)=n by omega]]
      omega

theorem zeroCount_eq (x n : Nat) (h : n<8192) : zeroCount n x = zeros x n := by
  rw [zeroCount,count_even _ _ (by omega),count_even _ _ (by omega),partition]

private theorem frcE {α} (z : Nat) (k : Nat → α) : CAP.frcN z k=k z := rfl
theorem layer_sound {n raw rates next : Nat} (nr : rates<30) (width : raw < 2^(8*n)) (ok : layer n raw rates next = true) :
    next = 8*zeros raw n ∧ ∀ i<n, bytes raw i 1 ≤ rates+2 := by
  simp only [layer,frcE,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,h32⟩,hlim⟩,cnt⟩ := ok
  have rep := CAP.packSum_slot 8 n raw width
  have un : units 8 n = CAP.packSum 8 n (fun _ => 1) := CAP.ones_eq 8 n (by decide)
  have b32 := CAP.slots_lt_of_and_hi 8 5 n (CAP.slot 8 raw) (by decide) (fun i _ => CAP.slot_lt _ _ _) (by simpa only [rep,← un,show (2:Nat)^8-2^5=224 by decide] using h32)
  let c := 125-rates
  let f := fun j => CAP.slot 8 raw j+c
  have fit (i : Nat) (hi : i<n) : f i < 2^8 := by have := b32 i hi; dsimp [f,c]; omega
  have packed : CAP.packSum 8 n f = raw+c*units 8 n := by
    unfold f; rw [CAP.packSum_add,rep,CAP.packSum_const,← un]
  have bounded := CAP.slots_lt_of_and_hi 8 7 n f (by decide) fit (by simpa only [packed,← un,c,show (2:Nat)^8-2^7=128 by decide] using hlim)
  refine ⟨by simpa only [zeroCount_eq _ _ hn] using cnt.symm,?_⟩
  intro i hi
  have h := bounded i hi
  change CAP.slot 8 raw i ≤ rates+2
  dsimp [f,c] at h
  omega
#print axioms layer_sound
end T20.FaceRate
