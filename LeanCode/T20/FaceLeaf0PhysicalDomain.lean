import T20.FaceLeaf0Location
namespace T20.FaceLeaf0
open CaseGeometry FaceBinning
noncomputable section
abbrev vtx (f : Facet) (a : Axis) := third ⟨3*f.val+a.val,by omega⟩
def samePair (i j k l : Labels) := (i=k ∧ j=l) ∨ (i=l ∧ j=k)
instance (i j k l : Labels) : Decidable (samePair i j k l) := by unfold samePair; infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem actual_axes : ∀ f : Facet, (∀ a : Axis, samePair (first (edgeOf f a)) (lastV (edgeOf f a)) (vtx f (a+1)) (vtx f (a+2))) ∧
    ∀ a b c : Axis, a≠b → b≠c → c≠a → triangle mask (vtx f a) (vtx f b) (vtx f c) := by decide +kernel

private theorem symmetric (Y : Labels → V) (x y : Labels) : product Y x y = product Y y x := real_inner_comm _ _

theorem opposite_product (Y : Labels → V) (f : Facet) (a : Axis) :
    productAt Y f a = product Y (vtx f (a+1)) (vtx f (a+2)) := by
  rcases (actual_axes f).1 a with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · unfold productAt; rw [h1,h2]
  · unfold productAt; rw [h1,h2,symmetric]

theorem supported {Y : Labels → V} (h : Hull mask Y) (f : Facet) :
    0 ≤ supportPoly (productAt Y f 0) (productAt Y f 1) (productAt Y f 2) 0.805 := by
  have tri := (actual_axes f).2 0 1 2 (by decide) (by decide) (by decide)
  have z := h.supportNonnegative _ _ _ tri
  simp only [opposite_product]
  change 0 ≤ supportPoly (product Y (vtx f 1) (vtx f 2)) (product Y (vtx f 2) (vtx f 0)) (product Y (vtx f 0) (vtx f 1)) 0.805
  rwa [symmetric Y (vtx f 2) (vtx f 0)]

theorem one_weak {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a b : Axis) (hne : a≠b) :
    ¬(coordinate (located h f) a < sub (levelOf (located h f)) ∧ coordinate (located h f) b < sub (levelOf (located h f))) := by
  rw [located_weak,located_weak,opposite_product,opposite_product]
  intro ⟨wa,wb⟩
  have v (i j k : Axis) (ij : i≠j) (jk : j≠k) (ki : k≠i) := h.atMostOneWeak _ _ _ ((actual_axes f).2 i j k ij jk ki)
  fin_cases a <;> fin_cases b
  · exact (hne rfl).elim
  · exact v 2 1 0 (by decide) (by decide) (by decide) ⟨(symmetric Y (vtx f 1) (vtx f 2)) ▸ wa,wb⟩
  · exact v 1 2 0 (by decide) (by decide) (by decide) ⟨wa,(symmetric Y (vtx f 0) (vtx f 1)) ▸ wb⟩
  · exact v 2 0 1 (by decide) (by decide) (by decide) ⟨wa,(symmetric Y (vtx f 1) (vtx f 2)) ▸ wb⟩
  · exact (hne rfl).elim
  · exact v 0 2 1 (by decide) (by decide) (by decide) ⟨(symmetric Y (vtx f 2) (vtx f 0)) ▸ wa,wb⟩
  · exact v 1 0 2 (by decide) (by decide) (by decide) ⟨(symmetric Y (vtx f 0) (vtx f 1)) ▸ wa,wb⟩
  · exact v 0 1 2 (by decide) (by decide) (by decide) ⟨wa,(symmetric Y (vtx f 2) (vtx f 0)) ▸ wb⟩
  · exact (hne rfl).elim
#print axioms supported
end
end T20.FaceLeaf0
