import T20.HullFaceSupport
import T20.PhysicalPairedFace
import T20.GlobalHull
namespace T20.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem opposite_from_facets {m : ℕ} {Y : Config} (hy : admissible Y)
    (symm : ∀ i j, adjacent m i j = adjacent m j i)
    (planes : ∀ f ∈ faces m, ∃ (n : V) (s : ℝ), ‖n‖=1 ∧ 0.805<s ∧
      (∀ l ∈ f, ⟪n,Y l⟫=s) ∧ ∀ l, ⟪n,Y l⟫≤s)
    {i j k l : Label} (h : triangle m i j k) (g : triangle m i j l)
    (sides : PhysicalFace.oriented (Y i) (Y j) (Y k) * PhysicalFace.oriented (Y i) (Y j) (Y l) < 0) :
    0 ≤ TwoFace.chi (product Y i j) (product Y i k) (product Y j k) +
      TwoFace.chi (product Y i j) (product Y i l) (product Y j l) := by
  obtain ⟨n,s,hn,hs,plane,support⟩ := planes _ (triangle_in_faces symm h)
  have a := plane i (by simp)
  have b := plane j (by simp)
  have edge := edge_product_of_support (n:=n) (x:=Y i) (y:=Y j) (h:=0.805) hn (hy.2 _) (hy.2 _)
    (by norm_num) (hs.trans_eq a.symm) (hs.trans_eq b.symm)
  exact PhysicalFace.paired_chi _ _ _ _ n (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _)
    (by linarith only [hs]) a b (plane k (by simp)) (support l) (by linarith only [edge])
    (exposed_by_label hy h.2.2.1.symm) (exposed_by_label hy h.2.1)
    (exposed_by_label hy g.2.2.1.symm) (exposed_by_label hy g.2.1) sides
#print axioms opposite_from_facets
end
end T20.CaseGeometry
