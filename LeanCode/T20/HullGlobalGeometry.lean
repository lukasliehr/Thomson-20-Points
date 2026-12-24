import T20.GeometryCap805Bound
namespace T20
open CaseGeometry
noncomputable section

/-- The two tensor bounds needed for the strengthened support threshold. -/
structure ShellCertificates : Prop where
  capPole : Dummy.cap805.Checked 2 1 1
  capOrdinary : Dummy.cap805.Checked 1 1 1

namespace ShellCertificates
theorem support (c : ShellCertificates) {Y : Config} (hy : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334) :
    ∀ n : V, ‖n‖=1 → ∃ i, 0.805 < inner ℝ n (Y i) := by
  have e := Dummy.support805_of_valid (Dummy.cap805Valid c.capPole c.capOrdinary) hy hs hu
  simpa only [show (805/1000:ℝ)=0.805 by norm_num] using e

#print axioms support
end ShellCertificates
end
end T20
