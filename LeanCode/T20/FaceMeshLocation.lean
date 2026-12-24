import T20.FaceMeshTriangle
import T20.FaceCutDomains
namespace T20.FaceGraph
open CaseGeometry FaceBinning
noncomputable section
private theorem triangle_corners {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet)
    (a b c : Axis) (ab : a≠b) (bc : b≠c) (ca : c≠a) :
    triangle m.mask (cornerV m f a) (cornerV m f b) (cornerV m f c) := by
  have cyc (j : Axis) : adjacent m.mask (cornerV m f (j+1)) (cornerV m f (j+2)) = true := by
    have e := (edge_list m ok).adjacent (edgeAt m f j)
    change adjacent m.mask (first m _) (lastV m _)=true at e
    rcases sorted_ends ok f j with ⟨z,w⟩|⟨z,w⟩ <;> rw [z,w] at e
    · exact e
    · exact (h.symmetric _ _).trans e
  have ordered (i j : Axis) (ne : i≠j) : adjacent m.mask (cornerV m f i) (cornerV m f j)=true := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact cyc 0 | exact cyc 1 | exact cyc 2 | exact (h.symmetric _ _).trans (cyc 0) | exact (h.symmetric _ _).trans (cyc 1) | exact (h.symmetric _ _).trans (cyc 2)
  have neq {i j : Label} (v : adjacent m.mask i j=true) : i≠j := by rintro rfl; rw [h.loopless] at v; contradiction
  exact ⟨neq (ordered _ _ ab),neq (ordered _ _ bc),neq (ordered _ _ ca),ordered _ _ ab,ordered _ _ bc,ordered _ _ ca⟩

theorem supported {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet) :
    0 ≤ supportPoly (productAt m Y f 0) (productAt m Y f 1) (productAt m Y f 2) 0.805 := by
  have tri := triangle_corners ok h f 0 1 2 (by decide) (by decide) (by decide)
  have hs := h.supportNonnegative _ _ _ tri
  simp only [opposite ok]
  change 0 ≤ supportPoly (product Y (cornerV m f 1) (cornerV m f 2)) (product Y (cornerV m f 2) (cornerV m f 0))
    (product Y (cornerV m f 0) (cornerV m f 1)) 0.805
  rwa [show product Y (cornerV m f 2) (cornerV m f 0)=product Y (cornerV m f 0) (cornerV m f 2) from real_inner_comm ..]
theorem one_weak {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet) (a b : Axis) (ne : a≠b) :
    ¬(productAt m Y f a < 0.425 ∧ productAt m Y f b < 0.425) := by
  rw [opposite ok,opposite ok]
  intro ⟨wa,wb⟩
  have symm (i j : Label) : product Y i j=product Y j i := real_inner_comm _ _
  have v (x y z : Axis) (xy : x≠y) (yz : y≠z) (zx : z≠x) := h.atMostOneWeak _ _ _ (triangle_corners ok h f x y z xy yz zx)
  fin_cases a <;> fin_cases b
  · exact (ne rfl).elim
  · exact v 2 1 0 (by decide) (by decide) (by decide) ⟨(symm (cornerV m f 1) (cornerV m f 2)) ▸ wa,wb⟩
  · exact v 1 2 0 (by decide) (by decide) (by decide) ⟨wa,(symm (cornerV m f 0) (cornerV m f 1)) ▸ wb⟩
  · exact v 2 0 1 (by decide) (by decide) (by decide) ⟨wa,(symm (cornerV m f 1) (cornerV m f 2)) ▸ wb⟩
  · exact (ne rfl).elim
  · exact v 0 2 1 (by decide) (by decide) (by decide) ⟨(symm (cornerV m f 2) (cornerV m f 0)) ▸ wa,wb⟩
  · exact v 1 0 2 (by decide) (by decide) (by decide) ⟨(symm (cornerV m f 0) (cornerV m f 1)) ▸ wa,wb⟩
  · exact v 0 1 2 (by decide) (by decide) (by decide) ⟨wa,(symm (cornerV m f 2) (cornerV m f 0)) ▸ wb⟩
  · exact (ne rfl).elim
def addresses {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) := assignment h (edge_list m ok)
def axisBin {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet) (l : Level) (a : Axis) :=
  lower l (addresses ok h (edgeAt m f a))
def localFrac {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet) (l : Level) (a : Axis) :=
  fraction l (axisBin ok h f l a) (productAt m Y f a)
theorem inside {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet) (l : Level) (a : Axis) :
    localFrac ok h f l a ∈ Set.Icc 0 1 ∧
    GridSupport.lerp (localFrac ok h f l a) (GridAngle.knot (sub l) (axisBin ok h f l a))
        (GridAngle.knot (sub l) (axisBin ok h f l a+1)) = productAt m Y f a := by
  have eq := interpolate l _ (edgeBand h (edge_list m ok) (edgeAt m f a)).1 (edgeBand h (edge_list m ok) (edgeAt m f a)).2
  exact eq
theorem weak_bins {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (f : Facet) (l : Level) (a b : Axis) (ne : a≠b) :
    ¬(axisBin ok h f l a < sub l ∧ axisBin ok h f l b < sub l) := by
  have e (k : Axis) : axisBin ok h f l k < sub l ↔ productAt m Y f k < 0.425 :=
    weak_iff _ (edgeBand h (edge_list m ok) _).1 (edgeBand h (edge_list m ok) _).2 l
  simpa only [e] using one_weak ok h f a b ne
#print axioms weak_bins
end
end T20.FaceGraph
