import Mathlib.Data.Nat.Bitwise
import T20.PairKernel
import Mathlib.Tactic

namespace T20.Pair
private def grow (m v k acc : Nat) : Id (ForInStep Nat) :=
  if v.testBit k then pure (.yield (acc ||| adj m k)) else pure (.yield acc)
private theorem grow_bits (m v j acc : Nat) (xs : List Nat) :
    ((forIn xs acc (grow m v)).run).testBit j = true ↔
      acc.testBit j = true ∨ ∃ k ∈ xs, v.testBit k = true ∧ (adj m k).testBit j = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases h : v.testBit k
    · simp only [grow,h,if_true,pure_bind,ih,Nat.testBit_or,Bool.or_eq_true,List.mem_cons]
      grind
    · simp only [grow,h,Bool.false_eq_true,if_false,pure_bind,ih,List.mem_cons]
      grind

theorem reach_bit (m v j : Nat) : (reach m v).testBit j = true ↔
    ∃ k<20, v.testBit k = true ∧ (adj m k).testBit j = true := by
  unfold reach
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change ((forIn (List.range 20) 0 (grow m v)).run).testBit j = true ↔ _
  simp [grow_bits]

private def bump (c k acc : Nat) : Id (ForInStep Nat) :=
  if c.testBit k then pure (.yield (acc+1)) else pure (.yield acc)
private theorem count_bits (c acc : Nat) (xs : List Nat) :
    (forIn xs acc (bump c)).run = acc + xs.countP (fun k => c.testBit k) := by
  induction xs generalizing acc with
  | nil => simp
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases h : c.testBit k
    · simp [bump,h,ih]; omega
    · simp [bump,h,ih]

def commonCount (m i j : Nat) := (List.range 20).countP fun k =>
    ((adj m i).testBit k && (adj m j).testBit k)

theorem slot_eq (m i j : Nat) : slot m i j =
    let a := adj m i
    let b := adj m j
    let c := a &&& b
    if a.testBit j then 0 else if c ≠ 0 then
      (if reach m c &&& c ≠ 0 then 5 else 1) + min 4 (commonCount m i j)
    else if reach m a &&& b ≠ 0 then 1 else if reach m a &&& reach m b ≠ 0 then 10 else 11 := by
  unfold slot
  simp only [bne_iff_ne, Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · rfl
  · split
    · change (if _ then 5 else 1) + (min 4 ((forIn (List.range 20) 0 (bump (adj m i &&& adj m j))).run)) = _
      simp [count_bits,commonCount,Nat.testBit_and]
    · split <;> rfl

def PackedEdge (m : Nat) (i j : Fin 20) := (adj m i).testBit j = true
instance (m) (i j : Fin 20) : Decidable (PackedEdge m i j) := by unfold PackedEdge; infer_instance
def Shared (m : Nat) (i j k : Fin 20) := PackedEdge m i k ∧ PackedEdge m j k
def Opposite (m : Nat) (i j : Fin 20) := ∃ k l, Shared m i j k ∧ Shared m i j l ∧ PackedEdge m k l
def ThreeStep (m : Nat) (i j : Fin 20) := ∃ k l, PackedEdge m i k ∧ PackedEdge m k l ∧ PackedEdge m j l
def FourStep (m : Nat) (i j : Fin 20) := ∃ k l h, PackedEdge m i k ∧ PackedEdge m k h ∧ PackedEdge m j l ∧ PackedEdge m l h

instance (m) (i j k : Fin 20) : Decidable (Shared m i j k) := by unfold Shared; infer_instance
instance (m) (i j : Fin 20) : Decidable (Opposite m i j) := by unfold Opposite; infer_instance
instance (m) (i j : Fin 20) : Decidable (ThreeStep m i j) := by unfold ThreeStep; infer_instance
instance (m) (i j : Fin 20) : Decidable (FourStep m i j) := by unfold FourStep; infer_instance
def FitsRows (m : Nat) := ∀ i : Fin 20, adj m i < 2^20
private theorem bit_lt {m : Nat} (h : FitsRows m) (i : Fin 20) (k : Nat) (hk : (adj m i).testBit k) : k < 20 := by
  by_contra! hn
  have hi := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (h i) (Nat.pow_le_pow_right (by decide) hn))
  rw [hi] at hk
  contradiction

private theorem meet {u v : Nat} (hv : ∀ k, v.testBit k → k < 20) :
    u &&& v ≠ 0 ↔ ∃ k : Fin 20, u.testBit k = true ∧ v.testBit k = true := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and,Bool.and_eq_true] at hj
    exact ⟨⟨j,hv j hj.2⟩,hj⟩
  · rintro ⟨j,hu,hv⟩ he
    have h : (u &&& v).testBit j = true := by simp [Nat.testBit_and,hu,hv]
    simp [he] at h

private theorem rb (m v : Nat) (j : Fin 20) : (reach m v).testBit j = true ↔
    ∃ k : Fin 20, v.testBit k = true ∧ PackedEdge m k j := by
  rw [reach_bit]
  exact ⟨fun ⟨k,h,a,b⟩ => ⟨⟨k,h⟩,a,b⟩, fun ⟨k,a,b⟩ => ⟨k,k.isLt,a,b⟩⟩

theorem slot_semantics (m : Nat) (fits : FitsRows m) (i j : Fin 20) :
    slot m i j =
      (if PackedEdge m i j then 0 else if ∃ k, Shared m i j k then
        (if Opposite m i j then 5 else 1)+min 4 (commonCount m i j)
      else if ThreeStep m i j then 1 else if FourStep m i j then 10 else 11) := by
  classical
  let a := adj m i; let b := adj m j; let c := a &&& b
  have cb (k : Fin 20) : c.testBit k = true ↔ Shared m i j k := by simp [c,a,b,Nat.testBit_and,Shared,PackedEdge]
  have cc : c ≠ 0 ↔ ∃ k, Shared m i j k := meet (bit_lt fits j)
  have cv (k) (hk : c.testBit k = true) : k < 20 := by
    rw [show c = a &&& b from rfl,Nat.testBit_and,Bool.and_eq_true] at hk
    exact bit_lt fits j k hk.2
  have op : reach m c &&& c ≠ 0 ↔ Opposite m i j := by
    rw [meet cv]; simp only [rb,cb,Opposite]; grind
  have three : reach m a &&& b ≠ 0 ↔ ThreeStep m i j := by
    rw [meet (bit_lt fits j)]; simp only [rb,ThreeStep,PackedEdge,a]; grind
  have four : reach m a &&& reach m b ≠ 0 ↔ FourStep m i j := by
    have v (k) (hk : (reach m b).testBit k) := (reach_bit _ _ _).mp hk
    rw [meet (fun k hk => by obtain ⟨l,hl,_,hs⟩ := v k hk; exact bit_lt fits ⟨l,hl⟩ k hs)]
    simp only [rb,FourStep,PackedEdge,a,b]; grind
  rw [slot_eq]
  change (if PackedEdge m i j then _ else if c ≠ 0 then _ else _) = _
  simp only [cc,op,three,four,a,b,c]
#print axioms slot_semantics
end T20.Pair
