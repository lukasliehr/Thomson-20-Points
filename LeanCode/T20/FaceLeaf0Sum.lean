import T20.FaceLeaf0Semantics
import T20.FaceLeaf0Nonedge
namespace T20.FaceLeaf0
open Finset
noncomputable section

structure RowWeights where
  mass : Fin 448 → ℝ
  nonnegative : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1

def rowPrice (h : Fin 190) (j : Fin 448) : ℝ :=
  ((∑ k : Fin 7, ((coeff h k * FaceNonedge.entry (slot h) j k : ℤ):ℝ)) - (diagLoss h:ℝ))/262144

def nonedgeValue (h : Fin 190) (w : RowWeights) : ℝ :=
  if classId h = 0 then 0 else ∑ j,w.mass j * rowPrice h j

theorem nonedge_lower (h : Fin 190) (w : RowWeights) : (fee h:ℝ) ≤ nonedgeValue h w := by
  by_cases he : classId h = 0
  · have zero := booked h
    rw [if_pos he] at zero
    simp [nonedgeValue,he,zero]
  · rw [nonedgeValue,if_neg he]
    calc
      (fee h:ℝ) = ∑ j,w.mass j*(fee h:ℝ) := by rw [← sum_mul,w.total,one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<262144)).mpr
        exact_mod_cast nonedges h he j) (w.nonnegative j)

structure LeafPoint where
  edgeAddress : Facet → Address
  corners : ∀ f, Distribution (chooseCube f (edgeAddress f))
  rows : Fin 190 → RowWeights

def faceValue (u : LeafPoint) (f : Facet) :=
  contribution f (chooseCube f (u.edgeAddress f)) (u.corners f)

def tableValue (u : LeafPoint) : ℝ :=
  (-(∑ i ∈ range 500,(X i:ℝ)^2)/64 - (∑ i ∈ range 20,(X (500+i):ℝ)*Real.pi*2048) +
    (∑ i ∈ range 190,nonedgeValue (Fin.ofNat 190 i) (u.rows (Fin.ofNat 190 i))) +
    ∑ i ∈ range 36,faceValue u (Fin.ofNat 36 i))/2^36

theorem sum_lower (hb : ∀ s, binds s) (hp : ∀ f, projects f) (hc : ∀ f, covers f) (u : LeafPoint) :
    (150881568334:ℝ)/10^9 < tableValue u := by
  apply ceiling_of_contributions
  · intro i hi
    have h := nonedge_lower (Fin.ofNat 190 i) (u.rows (Fin.ofNat 190 i))
    simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt hi] using h
  · intro i hi
    let f := Fin.ofNat 36 i
    have h := cell_lower hb f (hp f) _ (u.corners f) (chosenOK f (hc f) (u.edgeAddress f))
    change (faceMin i:ℝ) ≤ faceValue u f
    have v : f.val = i := Nat.mod_eq_of_lt hi
    rw [← v]
    exact h
#print axioms sum_lower
end
end T20.FaceLeaf0
