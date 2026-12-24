import T20.GlobalCases
import T20.CensusRouted
import T20.CensusPermitted
namespace T20
open Hull20 CensusAssociation
noncomputable section
theorem adjacency_lane (m : ℕ) (i j : Fin 20) :
    CaseGeometry.adjacent m i j = laneGraph 32 m i j := by
  unfold CaseGeometry.adjacent Pair.adj Routing.bytes laneGraph
  rw [show (1 <<< (8*4):ℕ)=2^32 by decide]
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true (show j.val<32 by have := j.isLt; omega),Bool.and_true]
  congr 1
  omega

theorem position_of_target {G : AdjTable} {q : ℕ} (hq : q < 33493)
    (matchG : Same (laneGraph 24 (targetRow q)) G) :
    ∃ (r : CensusPosition) (σ : Equiv.Perm (Fin 20)),
      ∀ i j, CaseGeometry.adjacent r.mask i j = G (σ i) (σ j) := by
  obtain ⟨a,ha,k,hk,_,e,h⟩ := every_target hq
  obtain ⟨f,matchF⟩ := matchG
  let r : CensusPosition := ⟨a,ha,k,hk⟩
  refine ⟨r,e.symm.trans f,fun i j => ?_⟩
  rw [adjacency_lane]
  have he := h (e.symm i) (e.symm j)
  simp only [Equiv.apply_symm_apply] at he
  exact he.symm.trans (matchF _ _)

def CensusExhausted : Prop := ∀ G, Mesh G → (support G).card = 20 → PackedCensus.Permitted 20 G →
  ∃ q < 33493, Same (laneGraph 24 (targetRow q)) G

theorem position_of_atlas (allLevels : CensusExhausted) (T : Atlas) (sphere : T.Sphere) (pure : T.Pure)
    (connected : Linked (relation T) (support (relation T)))
    (sum : (∑ i,(T.nbr i).card) = 108) (degrees : ∀ i, 4 ≤ (T.nbr i).card ∧ (T.nbr i).card ≤ 7)
    (budget : Census.countDegree (relation T) 4+Census.countDegree (relation T) 7 ≤ 5) :
    ∃ (r : CensusPosition) (σ : Equiv.Perm (Fin 20)),
      ∀ i j, CaseGeometry.adjacent r.mask i j = relation T (σ i) (σ j) := by
  have size : (support (relation T)).card=20 := by rw [relation_support sphere.toRegular]; rfl
  obtain ⟨q,hq,e⟩ := allLevels _ (relation_mesh sphere.toRegular pure) size (PackedCensus.permitted_atlas T sphere pure connected sum degrees budget)
  exact position_of_target hq e
#print axioms position_of_target
#print axioms position_of_atlas
end
end T20
