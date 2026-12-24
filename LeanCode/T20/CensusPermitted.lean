import T20.CensusReach
namespace T20.PackedCensus
open T20.Hull20 Finset
noncomputable section

/-- A contraction chain in which every intermediate graph satisfies the checked backwards filter. -/
inductive Permitted : Nat → AdjTable → Prop where
 | base {G} : Same octahedral G → Census.histAllowed 6 (Census.histogram G) = true → Permitted 6 G
 | step {n G u v a b} : Contractible G u v a b →
      (support (merge G u v)).card = n →
      Census.histAllowed (n+1) (Census.histogram G) = true →
      Permitted n (merge G u v) → Permitted (n+1) G

theorem permit_stack {n G} (stack : Stack n G) (mesh : Mesh G) (small : n≤20)
    (size : (support G).card=n) (keep : Census.histAllowed n (Census.histogram G)=true) : Permitted n G := by
  induction stack with
  | oct h => exact .base h keep
  | contract h len prev ih =>
    exact .step h len keep (ih (h.merge_mesh mesh) (by omega) len
      (Census.merge_allowed h mesh (stack_min prev) (by omega) size keep))

theorem permitted_atlas (T : Atlas) (sphere : T.Sphere) (pure : T.Pure)
    (connected : Linked (relation T) (support (relation T)))
    (sum : (∑ i, (T.nbr i).card) = 108)
    (degrees : ∀ i, 4 ≤ (T.nbr i).card ∧ (T.nbr i).card ≤ 7)
    (budget : Census.countDegree (relation T) 4 + Census.countDegree (relation T) 7 ≤ 5) :
    Permitted 20 (relation T) := by
  have sz : (support (relation T)).card = 20 := by rw [relation_support sphere.toRegular]; rfl
  have bounds (i) (_ : i ∈ support (relation T)) : 4 ≤ Census.degree (relation T) i ∧
      Census.degree (relation T) i ≤ 7 := by simpa [Census.degree] using degrees i
  have wt : ∑ i ∈ support (relation T), Census.degree (relation T) i = 108 := by
    simpa only [relation_support sphere.toRegular,Census.degree,relation_hood] using sum
  exact permit_stack (atlas_contractions T sphere pure connected sum) (relation_mesh sphere.toRegular pure)
    (by decide) sz (Census.final_allowed bounds sz wt budget)

#print axioms permitted_atlas
end
end T20.PackedCensus
