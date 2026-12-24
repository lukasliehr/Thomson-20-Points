import T20.Independent12.Vectors

namespace T20.FaceBanks.Vectors
theorem pass (p : FaceSparse.Page) (start size : Nat)
    (h : CAP.Enum.allBelow (fun j => bottom p (start+j)) size = true) :
    CAP.Enum.allBelow (fun j => Scatter.leaf p (start+j)) size = true := by
  simpa only [bottom_eq,Aligned.bottom_eq] using h
#print axioms pass
end T20.FaceBanks.Vectors
