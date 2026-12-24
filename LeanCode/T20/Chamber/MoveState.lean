import T20.Chamber.MoveBandEdges
namespace T20.Chamber.Move
open Finset CaseGeometry FaceBinning
noncomputable section

open Routing TerminalDomain

def limit (r : Id) (p : PairId) (b : Bool) :=
  let a := kind r
  let n := step r
  if axis a n = p ∧ side a n = b then cut a n else state a n (cls a p) b

def Trial (r : Id) (Y : Config) :=
  Eligible (kind r) Y ∧ InState (kind r) (step r) Y ∧
    TrialAt (kind r) (step r) Y (axis (kind r) (step r))

theorem trial_bounds {r : Id} {Y : Config} (h : Trial r Y) (p : PairId) :
    (limit r p false:ℝ) ≤ position (kind r) Y p ∧
      (if contact (kind r) p then position (kind r) Y p < (limit r p true:ℝ)
        else position (kind r) Y p ≤ (limit r p true:ℝ)) := by
  have stateAt := h.2.1 p
  unfold Elt at stateAt
  have test := h.2.2
  unfold TrialAt at test
  constructor
  · simp only [limit]
    split
    · rename_i changeAt
      rw [changeAt.1,changeAt.2] at test
      exact test
    · exact stateAt.1
  · by_cases b : axis (kind r) (step r) = p ∧ side (kind r) (step r) = true
    · rw [b.1,b.2] at test
      simpa only [limit,if_pos b,if_true] using test
    · simp only [limit,if_neg b]
      exact stateAt.2

def onAxis (r : Id) (e : Fin 54) := edgeId (kind r) e.val
theorem edge_labels : ∀ g : Row, ∀ e : Fin 54,
    endpoints (edgeId g e.val) = (left g e,right g e) := by decide +kernel

def aligned (r : Id) := ∀ e : Fin 54,
  limit r (onAxis r e) false = (bytes (entryDomain r) (2*e.val) 1:ℤ) ∧
  limit r (onAxis r e) true = (bytes (entryDomain r) (2*e.val+1) 1:ℤ)

theorem bin_at (x : ℝ) (hx : 5921/20000 ≤ x) : index x = (bin x hx).val := by
  simp only [index,dif_pos hx]

theorem realized {r : Id} {Y : Config} (e : aligned r) (h : Trial r Y) :
    Bands.Realization r Y := by
  have hull : Hull (maskFor r) Y := h.1.2.2.1
  refine ⟨hull,?_⟩
  intro i
  have t := trial_bounds h (onAxis r i)
  have f : contact (kind r) (onAxis r i) = true := (edge_book _).1 i
  rw [(e i).1,(e i).2,if_pos f,position,if_pos f,raw,onAxis,edge_labels] at t
  have link : index (product Y (left (kind r) i) (right (kind r) i)) =
      (assignment hull (edges (Bands.graph r)) i).val := by
    unfold assignment
    exact bin_at _ _
  rw [link] at t
  exact_mod_cast t

#print axioms realized
end
end T20.Chamber.Move
