import T20.CensusDelta
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation CAP
noncomputable section
def guessed (base old m near : Nat) (i v a b : Vertex) :=
  let degree := fun k : Vertex => CAP.slot 5 old k.val
  base + (unitOrZero (degree i + 1 - fastPop m) + unitOrZero (fastPop near) +
      unitOrZero (degree a + 1) + unitOrZero (degree b + 1)) -
    sum4 (fun k => unitOrZero (degree k)) i v a b

def guardDelta (g m near : Nat) (i v a b : Vertex) :=
  guardForecast g m near i v a b && !(m.testBit a.val) && !(m.testBit b.val) &&
    Nat.beq ((CAP.slot 24 g i.val) &&& m) m

theorem guessed_eq {g m near : Nat} {i v a b : Vertex} (ok : guardDelta g m near i v a b=true) :
    guessed (graphHist g) (degrees g 20) m near i v a b = graphHist (PackedCensus.cutWord g i.val v.val m near) := by
  obtain ⟨⟨⟨check,am⟩,bm⟩,sub⟩ := (show ((guardForecast g m near i v a b=true ∧ m.testBit a.val=false) ∧ m.testBit b.val=false) ∧
     (CAP.slot 24 g i.val &&& m)=m by simpa only [guardDelta,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] using ok)
  have actual := useForecast check
  simp only [guardForecast,Bool.and_eq_true,bne_iff_ne,Nat.blt_eq,Nat.beq_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨iv,ia⟩,ib⟩,va⟩,vb⟩,ab⟩,lm⟩,ln⟩,ne⟩,u⟩,s⟩ := check
  have on : near.testBit i.val=true ∧ near.testBit a.val=true ∧ near.testBit b.val=true := by
    simp [ne,marked,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  let child := PackedCensus.cutWord g i.val v.val m near
  have popRow (z : Vertex) : fastPop (CAP.slot 24 child z.val) = Census.degree (laneGraph 24 child) z :=
    (fastPop_eq _).trans (pop_degree child z)
  have ci := degree_center i v iv lm ln on.1 u sub
  have cv := degree_fresh g i v lm ln
  have ca := degree_end i v a ia.symm va.symm lm ln am on.2.1 u
  have cb := degree_end i v b ib.symm vb.symm lm ln bm on.2.2 u
  apply Eq.trans _ actual
  change guessed _ _ _ _ _ _ _ _ = forecast _ _ child _ _ _ _
  simp only [guessed,forecast,sum4,popRow,degreeAt]
  rw [ci,cv,ca,cb]
end
end T20.PackedCensus
