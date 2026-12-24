import T20.FaceFast.Plane
namespace T20.FaceWide.Fast
open FaceSparse
noncomputable section

/-- A line stored at the positive size limit is admissible in the original
checker. Keep its exact check as a fallback if the packed guard declines. -/
def replay (p : FaceSparse.Page) (panel : Panel) (bank : Plane.Bank panel) (i : Nat) :=
  page p panel bank i || Plane.page p panel bank i

theorem verified {p panel i} (bank : Plane.Bank panel)
    (h : replay p panel bank i=true) : pageCheck p panel i=true := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · exact sound bank a
  · exact Plane.sound bank a

#print axioms verified
end
end T20.FaceWide.Fast
