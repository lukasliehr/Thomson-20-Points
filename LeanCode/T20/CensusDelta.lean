import T20.CensusForecast
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation CAP Finset
noncomputable section

theorem cutWord_ref (g i v m near : Nat) :
    PackedCensus.cutWord g i v m near = CensusAssociation.cutWord g i v m near := rfl

def maskSet (m : Nat) : Finset Vertex := univ.filter fun x => m.testBit x.val
theorem mask_mem (m : Nat) (x : Vertex) : x ∈ maskSet m ↔ m.testBit x.val = true := by simp [maskSet]
theorem mask_card (m : Nat) : (maskSet m).card = fastPop m := by
  rw [fastPop_eq,pop,bitsBelow_sum,←Fin.sum_univ_eq_sum_range]
  simp only [maskSet,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact sum_congr rfl fun i _ => by cases h : m.testBit i.val <;> rfl

theorem degree_fresh (g : Nat) (i v : Vertex) {m near : Nat} (hm : m<2^20) (hn : near<2^20) :
    Census.degree (laneGraph 24 (PackedCensus.cutWord g i.val v.val m near)) v = fastPop near := by
  rw [←mask_card]
  apply congrArg card
  ext k
  rw [hood_mem,mask_mem,cutWord_ref,CensusAssociation.cutWord_bit _ _ _ hm hn,if_pos rfl]

theorem degree_end {g m near : Nat} (i v a : Vertex) (ai : a≠i) (av : a≠v)
    (hm : m<2^20) (hn : near<2^20) (nm : m.testBit a.val=false) (atEnd : near.testBit a.val=true)
    (unused : col24 g v.val = 0) :
    Census.degree (laneGraph 24 (PackedCensus.cutWord g i.val v.val m near)) a = Census.degree (laneGraph 24 g) a + 1 := by
  have z := congrArg (fun w : Nat => w.testBit (24*a.val)) unused
  have old : v ∉ hood (laneGraph 24 g) a := by
    rw [hood_mem]
    have e : laneGraph 24 g a v = false := by simpa only [col24_bit,Nat.zero_testBit,laneGraph] using z
    rw [e]; decide
  have setEq : hood (laneGraph 24 (PackedCensus.cutWord g i.val v.val m near)) a =
      insert v (hood (laneGraph 24 g) a) := by
    ext k
    rw [hood_mem,mem_insert,hood_mem,cutWord_ref,CensusAssociation.cutWord_bit _ _ _ hm hn,if_neg av,nm,
      show (a==i)=false from beq_eq_false_iff_ne.mpr ai]
    by_cases kv : k=v <;> simp [kv,atEnd]
  exact (congrArg card setEq).trans (card_insert_of_notMem old)

theorem degree_center {g m near : Nat} (i v : Vertex) (iv : i≠v) (hm : m<2^20) (hn : near<2^20)
    (head : near.testBit i.val=true) (unused : col24 g v.val=0)
    (inside : (CAP.slot 24 g i.val &&& m)=m) :
    Census.degree (laneGraph 24 (PackedCensus.cutWord g i.val v.val m near)) i =
    Census.degree (laneGraph 24 g) i + 1 - fastPop m := by
  let U := hood (laneGraph 24 g) i
  have sub : maskSet m ⊆ U := by
    intro a ha
    have z := congrArg (fun w : Nat => w.testBit a.val) inside
    have ma := (mask_mem m a).mp ha
    rw [Nat.testBit_and,ma,Bool.and_true,cap_slot_bit (by have := a.isLt; omega)] at z
    exact hood_mem.mpr z
  have old : v ∉ U := by
    rw [show U=hood (laneGraph 24 g) i by rfl,hood_mem]
    have z := congrArg (fun w : Nat => w.testBit (24*i.val)) unused
    have e : laneGraph 24 g i v = false := by simpa only [col24_bit,Nat.zero_testBit,laneGraph] using z
    simp [e]
  have setEq : hood (laneGraph 24 (PackedCensus.cutWord g i.val v.val m near)) i = insert v (U \ maskSet m) := by
    ext k
    rw [hood_mem,mem_insert,mem_sdiff,mask_mem,cutWord_ref,CensusAssociation.cutWord_bit _ _ _ hm hn,if_neg iv]
    rw [show k ∈ U ↔ laneGraph 24 g i k = true from hood_mem]
    by_cases kv : k=v
    · simp [kv,head]
    by_cases ki : k=i
    · subst k; simp [iv]
    simp [kv,show (k==i)=false from beq_eq_false_iff_ne.mpr ki]
  have nv : v ∉ U \ maskSet m := fun h => old (mem_sdiff.mp h).1
  have sz := card_sdiff_add_card_eq_card sub
  rw [mask_card] at sz
  rw [Census.degree,setEq,card_insert_of_notMem nv]
  change _ = U.card+1-fastPop m
  omega
end
end T20.PackedCensus
