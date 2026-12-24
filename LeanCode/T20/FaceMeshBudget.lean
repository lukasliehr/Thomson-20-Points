import T20.FaceMeshAngles
import T20.FaceHullBins
namespace T20.FaceGraph
open Finset CaseGeometry
noncomputable section
def edgeProduct (m : Mesh) (Y : Label → V) (e : E) := product Y (first m e) (lastV m e)
def chordCos (m : Mesh) (Y : Label → V) (o : O) :=
  let e := eId m o
  TwoFace.chi (edgeProduct m Y e) (product Y (first m e) (tip m o)) (product Y (lastV m e) (tip m o))
def polar (m : Mesh) (Y : Label → V) (o : O) :=
  let e := eId m o
  angle (edgeProduct m Y e) (product Y (tip m o) (first m e)) (product Y (tip m o) (lastV m e))
def edge_list (m : Mesh) (ok : check m=true) : FaceBinning.EdgeList m.mask where
  left := first m
  right := lastV m
  order e := by change (first m e).val < (lastV m e).val; rw [(geomValues ok e 0).2.2.1,(geomValues ok e 0).2.2.2.1]; exact (at_edge ok e).1
  adjacent e := by change adj m (first m e).val (lastV m e).val=true; rw [(geomValues ok e 0).2.2.1,(geomValues ok e 0).2.2.2.1]; exact graph_edge ok e

theorem sum_all {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (G : Triple → ℝ) : (∑ o:O,G (key m o)) =
    ∑ i : Label,∑ j : Label,∑ k : Label,if j<k ∧ triangle m.mask i j k then G (i,j,k) else 0 := calc
  _ = ∑ p : {t : Triple // accepted m t}, G p.val := (cornerEquiv ok h).sum_comp (fun p => G p.val)
  _ = ∑ p ∈ (univ : Finset Triple).filter (accepted m), G p := by
    simpa using (sum_subtype_eq_sum_filter (s := (univ : Finset Triple)) (p := accepted m) G)
  _ = _ := by simp only [sum_filter,Fintype.sum_prod_type,accepted]

theorem angular_sum {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (M : Label → ℝ) :
    (∑ o : O, M (tip m o)*polar m Y o) = ∑ i,M i*(2*Real.pi) := by
  let F (p : Triple) := M p.1 * angle (product Y p.2.1 p.2.2) (product Y p.1 p.2.1) (product Y p.1 p.2.2)
  change (∑ o : O, F (key m o)) = _
  rw [sum_all ok h]; apply sum_congr rfl; intro i _
  rw [← h.angles i,mul_sum]; apply sum_congr rfl; intro j _
  rw [mul_sum]; apply sum_congr rfl; intro k _
  split <;> simp_all [F]

theorem sum_pairs {m : Mesh} (ok : check m=true) (f : O → ℝ) :
    ∑ o,f o = ∑ e,(f (occur m e 0)+f (occur m e 1)) := by
  simpa only [Fintype.sum_prod_type,Fin.sum_univ_two,permEdges,Equiv.coe_fn_symm_mk] using ((permEdges m ok).symm.sum_comp f).symm

theorem oriented_zero {m : Mesh} (ok : check m=true) (H : E → ℝ) :
    (∑ o : O, (if signId m o=0 then -1 else 1)*H (eId m o)) = 0 := by
  rw [sum_pairs ok]; simp only [((inverses ok).2 _ _).1,((inverses ok).2 _ _).2.1]
  simp

theorem edge_dual {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (D : E → ℝ) (hd : ∀ e,0≤D e) :
    0 ≤ ∑ o : O,D (eId m o)*chordCos m Y o := by
  rw [sum_pairs ok]
  apply sum_nonneg; intro e _
  have op := h.opposite _ _ _ _ (distinctTips ok e) (actual_triangle ok h e 0).2 (actual_triangle ok h e 1).2
  simpa only [chordCos,((inverses ok).2 _ _).1,←mul_add] using (show 0 ≤ D e*(chordCos m Y (occur m e 0)+chordCos m Y (occur m e 1)) by
    apply mul_nonneg (hd e); simpa only [chordCos,edgeProduct,((inverses ok).2 _ _).1] using op)

theorem signed_budget {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y)
    (M : Label → ℝ) (H D : E → ℝ) (hd : ∀ e,0≤D e) :
    (∑ o : O,((if signId m o=0 then -1 else 1)*H (eId m o) + M (tip m o)*polar m Y o - D (eId m o)*chordCos m Y o)) ≤
      ∑ i,M i*(2*Real.pi) := by
  rw [sum_sub_distrib,sum_add_distrib,oriented_zero ok,angular_sum ok h]
  linarith only [edge_dual ok h D hd]
#print axioms signed_budget
end
end T20.FaceGraph
