import T20.CensusReject
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation Finset
noncomputable section
def marked (i a b : Vertex) := (1 <<< i.val) ||| (1 <<< a.val) ||| (1 <<< b.val)
theorem marked_off {i a b k : Vertex} (ki : k ≠ i) (ka : k ≠ a) (kb : k ≠ b) :
    (marked i a b).testBit k.val = false := by
  simp only [marked,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  simp [Fin.val_inj,Ne.symm ki,Ne.symm ka,Ne.symm kb]

theorem ordinary_degree {g move near : Nat} {i v a b k : Vertex} (iv : i ≠ v)
    (ki : k≠i) (kv : k≠v) (ka : k≠a) (kb : k≠b)
    (hm : move < 2^20) (hn : near < 2^20)
    (ne : near = move ||| marked i a b) (unused : col24 g v.val = 0)
    (sub : (col24 g i.val &&& CensusAssociation.spread move) = CensusAssociation.spread move) :
    Census.degree (laneGraph 24 (PackedCensus.cutWord g i.val v.val move near)) k = Census.degree (laneGraph 24 g) k := by
  let G := laneGraph 24 g
  let K := laneGraph 24 (PackedCensus.cutWord g i.val v.val move near)
  have fresh : G k v = false := by
    have z := congrArg (fun w : Nat => w.testBit (24*k.val)) unused
    simpa only [G,laneGraph,col24_bit,Nat.zero_testBit] using z
  have nbr (h : move.testBit k.val = true) : G k i = true := by
    have z := congrArg (fun w : Nat => w.testBit (24*k.val)) sub
    simpa only [G,laneGraph,Nat.testBit_and,col24_bit,spread_bit move hm,h,Bool.and_true] using z
  have flag : near.testBit k.val = move.testBit k.val := by rw [ne,Nat.testBit_or,marked_off ki ka kb,Bool.or_false]
  have probe (j : Vertex) : K k j = (if j=v then move.testBit k.val else
      G k j && !((j==i) && move.testBit k.val)) := by
    change laneGraph 24 (CensusAssociation.cutWord _ _ _ _ _) k j = _
    rw [cutWord_bit _ _ _ hm hn,if_neg kv,flag]
    simp [G,show (k==i)=false from beq_eq_false_iff_ne.mpr ki]
  cases mk : move.testBit k.val
  · have e : hood K k = hood G k := by
      ext j; rw [hood_mem,hood_mem,probe,mk]
      by_cases hj : j=v <;> simp_all
    exact congrArg card e
  · let p := Equiv.swap i v
    have e (j) : K k j = G k (p j) := by
      rw [probe,mk]
      by_cases jv : j=v
      · subst j; simp [p,nbr mk]
      by_cases ji : j=i
      · subst j; simp [p,iv,fresh]
      simp [p,Equiv.swap_apply_of_ne_of_ne ji jv,jv,show (j==i)=false from beq_eq_false_iff_ne.mpr ji]
    apply Finset.card_bij (fun j _ => p j) (fun j hj => hood_mem.mpr ((e _).symm.trans (hood_mem.mp hj)))
      (fun _ _ _ _ he => p.injective he)
    intro j hj
    exact ⟨p.symm j,hood_mem.mpr (by rw [e,p.apply_symm_apply];exact hood_mem.mp hj),p.apply_symm_apply _⟩

theorem sum_four {f h : Vertex → Nat} {a b c d : Vertex} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (same : ∀ k, k≠a → k≠b → k≠c → k≠d → f k = h k) :
    (∑ k, f k) + h a + h b + h c + h d = (∑ k, h k) + f a + f b + f c + f d := by
  classical
  let S : Finset Vertex := {a,b,c,d}
  have eq : (univ \ S).sum f = (univ \ S).sum h := by
    apply sum_congr rfl
    intro k hk
    have out := (mem_sdiff.mp hk).2
    simp only [S,mem_insert,mem_singleton] at out
    exact same k (by tauto) (by tauto) (by tauto) (by tauto)
  have e1 := sum_sdiff (subset_univ S) (f:=f)
  have e2 := sum_sdiff (subset_univ S) (f:=h)
  rw [eq] at e1
  simp only [S,sum_insert (by simp [ab,ac,ad] : a ∉ ({b,c,d}:Finset Vertex)),
    sum_insert (by simp [bc,bd] : b ∉ ({c,d}:Finset Vertex)),
    sum_insert (by simp [cd] : c ∉ ({d}:Finset Vertex)),sum_singleton] at e1 e2
  change (univ \ S).sum h + (f a + (f b + (f c + f d))) = _ at e1
  change (univ \ S).sum h + (h a + (h b + (h c + h d))) = _ at e2
  omega

end
end T20.PackedCensus
