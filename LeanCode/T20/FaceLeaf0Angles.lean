import T20.FaceLeaf0Geometry
namespace T20.FaceLeaf0
open Finset CaseGeometry
noncomputable section
abbrev Triple := Labels × Labels × Labels
def keys (o : Occ) : Triple := (third o,first (eId o),lastV (eId o))
def accepted (t : Triple) : Prop := t.2.1<t.2.2 ∧ triangle mask t.1 t.2.1 t.2.2
instance (t : Triple) : Decidable (accepted t) := by unfold accepted; infer_instance
def inv (t : Triple) := Fin.ofNat 108 ((List.finRange 108).findIdx fun o => keys o = t)
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem key_bijection : (∀ o : Occ, inv (keys o) = o) ∧ ∀ t, accepted t → keys (inv t) = t := by decide +kernel
def cornerEquiv : Occ ≃ {t : Triple // accepted t} where
  toFun o := ⟨keys o,(geometric_incidence.2 o).1,(geometric_incidence.2 o).2.1⟩
  invFun t := inv t.val
  left_inv := key_bijection.1
  right_inv t := Subtype.ext (key_bijection.2 _ t.property)

theorem sum_corner (G : Triple → ℝ) : ∑ o : Occ,G (keys o) =
    ∑ i : Labels, ∑ j : Labels, ∑ k : Labels, if j<k ∧ triangle mask i j k then G (i,j,k) else 0 := calc
  _ = ∑ t : {u : Triple // accepted u}, G t.val := cornerEquiv.sum_comp (fun t => G t.val)
  _ = ∑ t ∈ (univ : Finset Triple).filter accepted, G t := by
    simpa using (sum_subtype_eq_sum_filter (s := (univ : Finset Triple)) (p := accepted) G)
  _ = _ := by simp only [sum_filter,Fintype.sum_prod_type,accepted]

theorem angles_cancel {Y : Labels → V} (h : Hull mask Y) (M : Labels → ℝ) :
    (∑ o : Occ, M (third o)*angleAt Y o) = ∑ i, M i*(2*Real.pi) := by
  let G (t : Triple) := M t.1 * angle (product Y t.2.1 t.2.2) (product Y t.1 t.2.1) (product Y t.1 t.2.2)
  change (∑ o : Occ,G (keys o)) = _
  rw [sum_corner]
  apply sum_congr rfl
  intro i _
  rw [← h.angles i,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  split <;> simp_all [G]

theorem face_corrections {Y : Labels → V} (h : Hull mask Y) (M : Labels → ℝ) (H D : Edge → ℝ) (hd : ∀ e, 0 ≤ D e) :
    (∑ o : Occ, ((if sg o = 0 then -1 else 1)*H (eId o) + M (third o)*angleAt Y o - D (eId o)*chi Y o)) -
      (∑ i, M i*(2*Real.pi)) ≤ 0 := by
  rw [sum_sub_distrib,sum_add_distrib,transfer_cancel,angles_cancel h]
  linarith only [dihedral_nonnegative h D hd]
#print axioms face_corrections
end
end T20.FaceLeaf0
