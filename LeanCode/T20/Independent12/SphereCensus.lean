import T20.CensusExhaustionLink
namespace T20
open Hull20 CensusAssociation
noncomputable section

/-- Only geometric atlases are used to classify a twenty-point configuration.
These topological and combinatorial premises are inherited under contraction. -/
def SphereCensus : Prop := ∀ G, Mesh G → Linked G (support G) → Separates G →
  (support G).card = 20 →
  (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
  Census.histAllowed 20 (Census.histogram G) = true →
  ∃ q < 33493, Same (laneGraph 24 (targetRow q)) G

theorem position_of_sphere (allLevels : SphereCensus) (T : Atlas) (sphere : T.Sphere) (pure : T.Pure)
    (connected : Linked (relation T) (support (relation T)))
    (sum : (∑ i,(T.nbr i).card) = 108) (degrees : ∀ i, 4 ≤ (T.nbr i).card ∧ (T.nbr i).card ≤ 7)
    (budget : Census.countDegree (relation T) 4+Census.countDegree (relation T) 7 ≤ 5) :
    ∃ (r : CensusPosition) (σ : Equiv.Perm (Fin 20)),
      ∀ i j, CaseGeometry.adjacent r.mask i j = relation T (σ i) (σ j) := by
  have size : (support (relation T)).card=20 := by rw [relation_support sphere.toRegular]; rfl
  have wt : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
      6 * (support (relation T)).card := by
    rw [relation_support sphere.toRegular]
    simp only [relation_hood, sum, Finset.card_univ, Fintype.card_fin] <;> decide
  have keep := (PackedCensus.permitted_atlas T sphere pure connected sum degrees budget).allowed
  obtain ⟨q,hq,e⟩ := allLevels _ (relation_mesh sphere.toRegular pure) connected
    (sphere_separation sphere pure) size wt keep
  exact position_of_target hq e
#print axioms position_of_sphere
end
end T20
