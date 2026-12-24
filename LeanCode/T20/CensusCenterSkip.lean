import T20.CensusRelabel
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation Finset
noncomputable section

theorem degree_off_center {G : AdjTable} {i f u v k : Vertex} {C : Vertex → Bool} (bit : Bool)
    (ki : k≠i) (kf : k≠f) (off : G k f=false) :
    Census.degree G k ≤ Census.degree (detached G f.val i u v C bit) k := by
  let move := innerArc G i u v C bit
  let p := if move k then Equiv.swap i f else Equiv.refl Vertex
  apply Finset.card_le_card_of_injOn p _ p.injective.injOn
  intro j hj
  have ej := hood_mem.mp hj
  have jf : j≠f := fun h => by rw [h,off] at ej;contradiction
  have kf' : (k.val == f.val)=false := beq_eq_false_iff_ne.mpr (fun e => kf (Fin.ext e))
  have jf' : (j.val == f.val)=false := beq_eq_false_iff_ne.mpr (fun e => jf (Fin.ext e))
  have ki' := beq_eq_false_iff_ne.mpr ki
  apply hood_mem.mpr
  by_cases m : move k = true
  · rw [show p = Equiv.swap i f from if_pos m]
    by_cases ji : j=i
    · subst j
      rw [Equiv.swap_apply_left]
      change innerArc G i u v C bit k = true at m
      simp [detached,kf',m]
    · rw [Equiv.swap_apply_of_ne_of_ne ji jf]
      simp [detached,kf',jf',ej,ki',show (j==i)=false from beq_eq_false_iff_ne.mpr ji]
  · rw [show p = Equiv.refl _ from if_neg m]
    have no : innerArc G i u v C bit k = false := Bool.eq_false_iff.mpr m
    simp [detached,kf',jf',ej,ki',no]

def highSkip (n i raw k old : Nat) := Nat.blt k 20 && (k != i) && (k != n) &&
  Nat.blt (capDegree (n+1)) (CAP.slot 5 old k) && Nat.beq raw 0

theorem cannot_split {g n witness : Nat} {i u v : Vertex} {C : Vertex → Bool} {H : AdjTable}
    (hn : n<20) (skip : highSkip n i.val (col24 g n) witness (degrees g 20)=true)
    (rel : Same (detached (laneGraph 24 g) n i u v C true) H)
    (hk : Census.histAllowed (n+1) (Census.histogram H)=true) : False := by
  simp only [highSkip,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,bne_iff_ne] at skip
  obtain ⟨⟨⟨⟨wk,wi⟩,wn⟩,large⟩,unused⟩ := skip
  let k : Vertex := ⟨witness,wk⟩
  let f : Vertex := ⟨n,hn⟩
  have dead : laneGraph 24 g k f=false := by
    have z := congrArg (fun w : Nat => w.testBit (24*k.val)) unused
    simpa only [col24_bit,Nat.zero_testBit,laneGraph,f] using z
  have le := degree_off_center (u:=u) (v:=v) (C:=C) true
    (show k≠i from fun e => wi (congrArg Fin.val e)) (show k≠f from fun e => wn (congrArg Fin.val e)) dead
  have allow : Census.histAllowed (n+1) (Census.histogram (detached (laneGraph 24 g) n i u v C true))=true := by
    rw [histogram_invariant rel]; exact hk
  exact (Nat.not_lt_of_ge ((degreeAt g k).le.trans (le.trans (cap_allowed allow k)))) large
end
end T20.PackedCensus
