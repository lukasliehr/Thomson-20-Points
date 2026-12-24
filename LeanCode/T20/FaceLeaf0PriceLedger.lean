import T20.FaceLeaf0Radial
import T20.FaceLeaf0PhysicalEdge
import T20.FaceLeaf0Location
namespace T20.FaceLeaf0
open Finset T20.Harmonic
noncomputable section

def pairCharge (Y : Config) (h : Fin 190) :=
  ‖Y (firstV h)-Y (secondV h)‖⁻¹-2*bandKernel Y Pair.Accounting.rowRank faceFactor (firstV h) (secondV h)
def edgeCharge (Y : Config) (f : Facet) (a : Axis) := pairCharge Y (edgePair f a)/2

theorem edge_actual : ∀ f a, firstV (edgePair f a)=first (edgeOf f a) ∧ secondV (edgePair f a)=lastV (edgeOf f a) := by
  decide +kernel

private def edgeRecord (e : Edge) : Fin 190 := edgePair ⟨(occ e 0).val/3,by have := (occ e 0).isLt; omega⟩ ⟨(occ e 0).val%3,by omega⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem edge_records :
    (∀ e, classId (edgeRecord e)=0) ∧
    (∀ e e', edgeRecord e=edgeRecord e' → e=e') ∧
    (∀ h : Fin 190, classId h=0 → ∃ e, edgeRecord e=h) ∧
    (∀ f a, edgePair f a = edgeRecord (edgeOf f a)) := by decide +kernel

private theorem face_axis_sum (p : Occ → ℝ) :
    (∑ f : Facet, ∑ a : Axis,p ⟨3*f.val+a.val,by omega⟩) = ∑ o : Occ,p o := by
  have eq (f : Facet) (a : Axis) : (⟨3*f.val+a.val,by omega⟩:Occ) = finProdFinEquiv (f,a) :=
    Fin.ext (Nat.add_comm _ _)
  simp_rw [eq]
  exact (Fintype.sum_prod_type _).symm.trans ((finProdFinEquiv : Facet × Axis ≃ Occ).sum_comp p)

theorem edge_sum (Y : Config) :
    ∑ f, ∑ a, edgeCharge Y f a = ∑ h : Fin 190, if classId h=0 then pairCharge Y h else 0 := by
  simp only [edgeCharge,edge_records.2.2.2,edgeOf]
  rw [face_axis_sum (fun o => pairCharge Y (edgeRecord (eId o))/2), sum_occ]
  simp only [(occurrences.2 _ _).1]
  rw [← sum_filter]
  refine (sum_congr rfl fun e _ => show pairCharge Y (edgeRecord e)/2+pairCharge Y (edgeRecord e)/2 = pairCharge Y (edgeRecord e) by ring).trans ?_
  apply sum_bij (fun e _ => edgeRecord e)
  · exact fun e _ => mem_filter.mpr ⟨mem_univ _,edge_records.1 e⟩
  · exact fun e _ e' _ eq => edge_records.2.1 _ _ eq
  · intro h hh
    obtain ⟨e,he⟩ := edge_records.2.2.1 h (mem_filter.mp hh).2
    exact ⟨e,mem_univ _,he⟩
  · exact fun _ _ => rfl

theorem trace_exact :
    ((∑ k ∈ range 500,(X k:ℝ)^2)/64)/2^36 =
      ∑ i : Fin 20, ∑ l : Fin 6, Harmonic.gram (faceFactor l) i i := by
  let f := fun q => (X q:ℝ)/2^21 * ((X q:ℝ)/2^21)
  change _ = ∑ i : Fin 20, ∑ l : Fin 6, ∑ a : Fin (Pair.Accounting.rowRank l),f ((Pair.Accounting.rowOff l+a.val)*20+i.val)
  simp_rw [Nat.mul_comm _ 20]
  rw [Pair.Accounting.rows_layout,sum_div,sum_div]
  exact sum_congr rfl fun k _ => by dsimp [f]; ring

private theorem in_order (Y : Config) :
    pairs (fun i j => ‖Y i-Y j‖⁻¹-2*bandKernel Y Pair.Accounting.rowRank faceFactor i j) =
      ∑ h : Fin 190, pairCharge Y h := by
  let f := fun k : Nat => pairCharge Y (Fin.ofNat 190 k)
  calc
    _ = pairs (fun i j => f (Pair.rankOf i.val j.val)) := by
      unfold pairs
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      split_ifs with lt
      · have b := Pair.Accounting.rank_bound i j lt
        have ids := Pair.endpoint_order i j lt
        let h := Fin.ofNat 190 (Pair.rankOf i.val j.val)
        have hv : h.val=Pair.rankOf i.val j.val := Nat.mod_eq_of_lt b
        have hi : firstV h=i := Fin.ext ((congrArg Pair.firstLabel hv).trans ids.1)
        have hj : secondV h=j := Fin.ext ((congrArg Pair.secondLabel hv).trans ids.2)
        change _ = pairCharge Y h
        simp only [pairCharge,hi,hj]
      · rfl
    _ = ∑ k ∈ range 190,f k := Pair.Accounting.pairs_rank f
    _ = _ := (Fin.sum_univ_eq_sum_range f 190).symm.trans (sum_congr rfl fun h _ => congrArg (pairCharge Y) (Fin.ext (Nat.mod_eq_of_lt h.isLt)))

/-- Choose the physical nonedge mixtures simultaneously. The radial half-prices
on the 108 edge occurrences, the 136 nonedge prices and the trace fit inside the energy. -/
theorem physical_budget (Y : Config) (hy : admissible Y) (dom : Pair.Accounting.InMaskDomains mask Y) :
    ∃ w : Fin 190 → RowWeights,
      -(∑ k ∈ range 500,(X k:ℝ)^2)/64/2^36 +
       (∑ h : Fin 190, nonedgeValue h (w h))/2^36 +
       (∑ f,∑ a, edgeCharge Y f a) ≤ energy Y := by
  classical
  have pick (h : Fin 190) : ∃ w : RowWeights, nonedgeValue h w /2^36 ≤ if classId h=0 then 0 else pairCharge Y h := by
    by_cases e : classId h=0
    · let w : RowWeights := ⟨fun j => if j=0 then 1 else 0, fun _ => by positivity, by simp⟩
      exact ⟨w,by simp [nonedgeValue,e]⟩
    · obtain ⟨w,hw⟩ := nonedge_physical Y hy dom h e
      exact ⟨w,by simpa only [if_neg e,pairCharge] using hw⟩
  choose w bound using pick
  refine ⟨w,?_⟩
  have budget := subtract_kernels Y hy Pair.Accounting.rowRank faceFactor _ (fun _ _ _ => le_rfl)
  rw [in_order] at budget
  have sums := sum_le_sum (s:=univ) (fun h _ => bound h)
  rw [← sum_div] at sums
  rw [neg_div,neg_div,trace_exact,edge_sum,add_assoc]
  apply le_trans _ budget
  apply add_le_add le_rfl
  apply le_trans (add_le_add sums le_rfl)
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun h _ => by by_cases e : classId h=0 <;> simp [e]).le
theorem edge_dot (Y : Config) (f : Facet) (a : Axis) :
    Harmonic.dot3 (Y (firstV (edgePair f a))) (Y (secondV (edgePair f a))) = productAt Y f a := by
  rw [(edge_actual f a).1,(edge_actual f a).2,Harmonic.dot3_inner]; rfl

private theorem sign_addr : ∀ (f : Facet) (a : Axis),
    (edgeOf f a).val = edgeId f a ∧ (sg ⟨3*f.val+a.val,by omega⟩).val = side f a := by decide +kernel
theorem transfers_sum (Y : Config) : ∑ f, ∑ a, transfer f a (productAt Y f a) = 0 := by
  let H (e : Edge) := ∑ k : Fin 4, (X (520+4*e.val+k.val):ℝ)*
      FaceEdge.cheb (k.val+1) ((2*CaseGeometry.product Y (first e) (lastV e)-(FaceEdge.endp 0:ℝ)-(FaceEdge.endp 4:ℝ))/((FaceEdge.endp 4:ℝ)-(FaceEdge.endp 0:ℝ))) / 2^28
  let F (o : Occ) := (if sg o=0 then -1 else 1:ℝ)*H (eId o)
  have atFace (f : Facet) (a : Axis) : transfer f a (productAt Y f a) = F ⟨3*f.val+a.val,by omega⟩ := by
    let o : Occ := ⟨3*f.val+a.val,by omega⟩
    have s : sg o=0 ↔ side f a=0 := by rw [Fin.ext_iff]; exact (sign_addr f a).2 ▸ Iff.rfl
    change _ = (if sg o=0 then -1 else 1:ℝ)*H (edgeOf f a)
    unfold transfer H
    rw [mul_sum]
    apply sum_congr rfl; intro k _
    have val : X (520+4*edgeId f a+k.val) = X (520+4*(edgeOf f a).val+k.val) := by rw [(sign_addr f a).1]
    have sign : (if sg o=0 then -1 else 1:ℝ) = (if side f a=0 then -1 else 1:ℝ) := if_congr s rfl rfl
    rw [sign,val]
    dsimp only [productAt]
    ring
  simp_rw [atFace]
  rw [face_axis_sum]
  exact transfer_cancel H

theorem affine_charge (Y : Config) (hy : admissible Y) (f : Facet) (a : Axis) (x : Knot) (u : ℝ)
    (hu : 0≤u) (hv : u≤1)
    (t : productAt Y f a = (FaceEdge.left (edgeBin x):ℝ)+((FaceEdge.right (edgeBin x):ℝ)-(FaceEdge.left (edgeBin x):ℝ))*u) :
    ((1-u)*(line f a x false:ℝ)+u*(line f a x true:ℝ))/2^36 ≤ edgeCharge Y f a + transfer f a (productAt Y f a) := by
  have h := edge_physical Y hy f a x u hu hv ((edge_dot Y f a).trans t)
  rw [edge_dot] at h
  unfold edgeCharge pairCharge
  linarith only [h]
#print axioms physical_budget
#print axioms transfers_sum
end
end T20.FaceLeaf0
