import T20.GeometryPoleBindTwoT0
import T20.GeometryPoleBindTwoT1
import T20.GeometryPoleBindTwoT2
import T20.GeometryPoleBindTwoT3
import T20.GeometryPoleTwoBound
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
theorem twoValid : twoMark.Valid two :=
  ⟨TwoCurves.inverse,TwoCurves.radial,twoChecked0,twoChecked1,twoChecked2,twoChecked3⟩

theorem twoEnergy {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I) (S : Finset I) (hom : S⊆available p)
    (hcard : S.card=2) (each : ∀ j∈S,(740/1000:ℝ)≤gram Y p j)
    (hsum : 2*(765/1000:ℝ)≤∑ j∈S,gram Y p j) : 150.882635448 < energy Y :=
  twoEnergy_of_valid twoValid ha hs cap p S hom hcard each hsum
theorem twoSpokes {Y : Config} (ha : minimizes Y) {p j k : I} (hj : p≠j) (hk : p≠k) (hjk : j≠k) :
    (gram Y p j+gram Y p k)/2 < 0.765 :=
  twoSpokes_of_valid twoValid ha hj hk hjk
#print axioms twoSpokes
end T20.Valence
