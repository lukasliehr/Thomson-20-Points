import T20.CensusCutWord
import T20.CensusKernel
namespace T20.CensusAssociation
open T20.Hull20 CAP
open T20.Hull20.Census (newEdge Ring pos)
noncomputable section

theorem cutWord_bit (g : Nat) (fresh center : Vertex) {move near : Nat}
    (hm : move < 2^20) (hn : near < 2^20) (a b : Vertex) :
    laneGraph 24 (cutWord g center.val fresh.val move near) a b =
    (if a = fresh then near.testBit b.val else if b = fresh then near.testBit a.val else
      laneGraph 24 g a b && !(((a==center) && move.testBit b.val) || ((b==center) && move.testBit a.val))) := by
  have full (i : Vertex) : (1048575:Nat).testBit i.val = true := by
    rw [show 1048575=2^20-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
  simp only [laneGraph,cutWord,Nat.testBit_or,erased_bit,crossWord_bit hm,crossWord_bit hn,
    crossWord_bit (by decide : 1048575 < 2^20),full,Bool.and_true]
  by_cases eq : a=fresh
  · subst a
    by_cases eb : b=fresh
    · subst b; simp
    · simp [eb,show (b==fresh)=false from beq_eq_false_iff_ne.mpr eb]
  by_cases eb : b=fresh
  · subst b; simp [eq,show (a==fresh)=false from beq_eq_false_iff_ne.mpr eq]
  simp [eq,eb,show (a==fresh)=false from beq_eq_false_iff_ne.mpr eq,show (b==fresh)=false from beq_eq_false_iff_ne.mpr eb]

theorem cut_exact {g q : Nat} {i fresh : Vertex} {R : Ring} {s r move near : Nat}
    (hm : move < 2^20) (hn : near < 2^20) (h : laneGraph 24 g = Census.edge q)
    (m : ∀ a : Vertex, move.testBit a.val = (Nat.blt s (pos R a) && Nat.blt (pos R a) r))
    (f : ∀ a : Vertex, near.testBit a.val =
        ((a==i) || (Nat.ble s (pos R a) && Nat.ble (pos R a) r))) :
    laneGraph 24 (cutWord g i.val fresh.val move near) = newEdge q fresh.val i R s r := by
  funext a b
  rw [cutWord_bit _ _ _ hm hn,h]
  simp only [m,f,newEdge,beq_iff_eq,Fin.val_inj]

end
end T20.CensusAssociation
