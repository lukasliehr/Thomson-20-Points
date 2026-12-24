import T20.HullNeighborhoodCycle
import T20.HullLinkSuccessor
namespace T20.TangentCircle
open Real Finset
noncomputable section

variable {ι : Type} [Fintype ι]
structure RingOrder (f : ι → ℝ) where
  next : Equiv.Perm ι
  fresh : ∀ i,next i≠i
  least : ∀ i j,i≠j → gap (f i) (f (next i)) ≤ gap (f i) (f j)

theorem order_exists [Nontrivial ι] (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i,f i∈Set.Ioc (-π) π) : Nonempty (RingOrder f) := by
  classical
  have select (i : ι) : ∃ j,j≠i ∧ ∀ k,i≠k → gap (f i) (f j)≤gap (f i) (f k) := by
    obtain ⟨k,hk⟩ := exists_ne i
    obtain ⟨j,hj,least⟩ := exists_min_image (univ.erase i) (fun j => gap (f i) (f j))
      ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩
    exact ⟨j,(mem_erase.mp hj).1,fun l h => least l (mem_erase.mpr ⟨h.symm,mem_univ _⟩)⟩
  choose next ne low using select
  let e := Equiv.ofBijective next (Finite.injective_iff_bijective.mp (incoming_unique f inj ar next ne low))
  exact ⟨e,ne,low⟩

theorem RingOrder.different {f : ι → ℝ} (o : RingOrder f) (inj : Function.Injective f)
    (ar : ∀ i,f i∈Set.Ioc (-π) π) (sz : 3 ≤ Fintype.card ι) (i : ι) :
    o.next (o.next i) ≠ i := by
  classical
  intro e
  letI : Nonempty ι := ⟨i⟩
  have small (j : ι) : j=i ∨ j=o.next i := by
    apply closed_cycle f inj ar o.next o.fresh o.least (fun x => x=i ∨ x=o.next i) _ (a:=i) (.inl rfl)
    rintro x (rfl | h)
    · exact .inr rfl
    · exact .inl ((congrArg o.next h).trans e)
  have incl : (univ : Finset ι)⊆{i,o.next i} := fun j _ => by simpa using small j
  have cnt := (card_le_card incl).trans Finset.card_le_two
  rw [card_univ] at cnt
  omega

theorem arccos_le_gap {a b : ℝ} (ai : a∈Set.Ioc (-π) π) (bi : b∈Set.Ioc (-π) π) (ne : a≠b) :
    arccos (cos (a-b)) ≤ gap a b := by
  rcases le_total (gap a b) π with le|gt
  · rw [←gap_cos a b,arccos_cos (gap_positive ai bi ne).1.le le]
  · exact (arccos_le_pi _).trans gt
end
end T20.TangentCircle

namespace T20.CaseGeometry
open Finset TangentCircle
noncomputable section

def spokeAngle (Y : Config) (i j k : Label) := angle (product Y j k) (product Y i j) (product Y i k)

structure SelectedLink {Y : Config} (A : Faceted Y) (i : Label) (S : Finset Label) where
  next : Equiv.Perm ↥S
  fresh : ∀ j,next j≠j
  skips : ∀ j,next (next j) ≠ j
  consecutive : ∀ j k : S,adjacent A.mask j.val k.val=true → next j=k ∨ next k=j
  supported : S=A.neighbors i → ∀ j : S,triangle A.mask i j.val (next j).val
  angleBound : (∑ j : S,spokeAngle Y i j.val (next j).val)≤2*Real.pi

theorem Faceted.selectedLink {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (facial : faces A.mask⊆A.tiles)
    {i : Label} {S : Finset Label} (sub : S⊆A.neighbors i) (size : 3 ≤ S.card) :
    Nonempty (SelectedLink A i S) := by
  classical
  have sz : 3≤Fintype.card ↥S := by simpa using size
  haveI : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
  let arg (j : S) := az F j.val
  have edge (j : S) := (A.neighbor_iff ..).mp (sub j.property)
  have inj : Function.Injective arg := fun j k e =>
    Subtype.ext (A.azimuth_injective hy hh cap F (edge j) (edge k) e)
  have ar (j : S) : arg j∈Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  obtain ⟨o⟩ := order_exists arg inj ar
  have go (j k : S) (jk : adjacent A.mask j.val k.val=true) (short : turn F j.val k.val < Real.pi) : o.next j=k := by
    have ij := ((A.edge ..).mp (edge j)).1
    have ik := ((A.edge ..).mp (edge k)).1
    have neq := ((A.edge ..).mp jk).1
    have tri : triangle A.mask i j.val k.val := ⟨ij,neq,ik.symm,edge j,jk,(A.mask_sym ..).trans (edge k)⟩
    have min := A.minimal_short hy hh cap F (facial (triangle_in_faces A.mask_sym tri)) ij ik neq short
      (edge (o.next j)) (fun e => o.fresh j (Subtype.ext e.symm))
    exact inj (gap_injective (ar _) (ar _) (le_antisymm (o.least j k (fun eq => neq (congrArg Subtype.val eq))) min))
  refine ⟨⟨o.next,o.fresh,o.different inj ar sz,?_,?_,?_⟩⟩
  · intro j k ed
    have ij := ((A.edge ..).mp (edge j)).1
    have ik := ((A.edge ..).mp (edge k)).1
    have ne := ((A.edge ..).mp ed).1
    have tri : triangle A.mask i j.val k.val := ⟨ij,ne,ik.symm,edge j,ed,(A.mask_sym ..).trans (edge k)⟩
    have notpi := A.not_straight hy hh cap F (facial (triangle_in_faces A.mask_sym tri)) ij ik ne
    rcases lt_or_gt_of_ne notpi with s|s
    · exact Or.inl (go j k ed s)
    · have eq := gap_reverse (inj.ne (show j≠k from fun e => ne (congrArg Subtype.val e)))
      change turn F j.val k.val + turn F k.val j.val = _ at eq
      exact Or.inr (go k j ((A.mask_sym ..).trans ed) (by linarith only [eq,s]))
  · intro eq j
    obtain ⟨k,⟨tri,short⟩,_⟩ := A.short_successor hy hh cap facial F (edge j)
    have ks : k∈S := by rw [eq];exact (A.neighbor_iff ..).mpr ((A.mask_sym ..).trans tri.2.2.2.2.2)
    have pick := go j ⟨k,ks⟩ tri.2.2.2.2.1 short
    rw [pick];exact tri
  · rw [←sum_gaps arg inj ar o.next o.fresh o.least]
    apply sum_le_sum
    intro j _
    have pj := A.nonzero_projection hy hh cap F (edge j)
    have pk := A.nonzero_projection hy hh cap F (edge (o.next j))
    let δ := Real.arccos (Real.cos (arg j-arg (o.next j)))
    have ang : spokeAngle Y i j.val (o.next j).val = δ :=
      F.angle_at (hy.2 _) (hy.2 _) pj pk (Real.arccos_nonneg _) (Real.arccos_le_pi _)
        (Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _))
    rw [ang]
    exact arccos_le_gap (ar _) (ar _) (inj.ne (o.fresh j).symm)
#print axioms Faceted.selectedLink
end
end T20.CaseGeometry
