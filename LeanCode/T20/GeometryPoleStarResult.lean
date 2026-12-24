import T20.GeometryPoleBindStarT0
import T20.GeometryPoleBindStarT1
import T20.GeometryPoleBindStarT2
import T20.GeometryPoleBindStarT3
import T20.GeometryPoleStarBound
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
theorem starValid : starMark.Valid star :=
  ⟨StarCurves.inverse,StarCurves.radial,starChecked0,starChecked1,starChecked2,starChecked3⟩

theorem starEnergy {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I) (S : Finset I) (hom : S⊆available p)
    (hcard : S.card=3) (each : ∀ j∈S,(690/1000:ℝ)≤gram Y p j)
    (hsum : 3*(749/1000:ℝ)≤∑ j∈S,gram Y p j) : 150.887385405 < energy Y :=
  starEnergy_of_valid starValid ha hs cap p S hom hcard each hsum
theorem threeSpokes {Y : Config} (ha : minimizes Y) {p i j k : I}
    (hi : p≠i) (hj : p≠j) (hk : p≠k) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (gram Y p i+gram Y p j+gram Y p k)/3 < 0.749 :=
  threeSpokes_of_valid starValid ha hi hj hk hij hik hjk
#print axioms threeSpokes
end T20.Valence
