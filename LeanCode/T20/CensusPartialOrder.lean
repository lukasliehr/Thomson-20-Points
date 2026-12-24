import T20.CensusIncidenceLayer
import Mathlib.Logic.Equiv.Fintype
namespace T20.PackedCensus.PartialOrder
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation Finset
noncomputable section

def shortBasic (g n i old : Nat) (D : RingData) :=
  Nat.ble 4 D.degree && Nat.blt D.degree n && Nat.beq (CAP.slot 5 old i) D.degree &&
  prefixSteps D.ring D.prefixes && Nat.beq (rawRow g i) (CAP.slot 20 D.prefixes D.degree) &&
  allBelow (fun j => g.testBit (24 * dig D.forward j + dig D.forward ((j+1)%D.degree))) D.degree

theorem prefix_extension {g : Nat} {i : Vertex} {D : RingData} (lt : D.degree<20)
    (count : Census.degree (laneGraph 24 g) i = D.degree) (pf : prefixesValid D.ring D.prefixes=true)
    (last : rawRow g i.val = CAP.slot 20 D.prefixes D.degree) :
    ∃ p : Equiv.Perm Vertex, ∀ j<D.degree, (p (vertex j)).val=dig D.forward j := by
  classical
  have word : rawRow g i.val = prefixBit D.forward D.degree := last.trans (prefix_at pf (Nat.le_refl D.degree))
  have dig_eq (j : Nat) : digit D.forward j = dig D.forward j := Nat.and_comm _ _
  have lim (j : Nat) (hj : j<D.degree) : dig D.forward j<20 := by
    have t := (prefix_spec D.forward D.degree (dig D.forward j)).mpr ⟨j,hj,dig_eq j⟩
    rw [←word] at t
    by_contra! ge
    have z := Nat.testBit_lt_two_pow ((row_lt g i.val).trans_le (Nat.pow_le_pow_right (by decide) ge))
    rw [z] at t;contradiction
  let F (j : Fin D.degree) : Vertex := ⟨dig D.forward j.val,lim _ j.isLt⟩
  have hits (z : Vertex) : laneGraph 24 g i z=true ↔ ∃ j<D.degree, dig D.forward j=z.val := by
    rw [←row_bit,word,prefix_spec]
    simp only [dig_eq]
  have im : univ.image F = hood (laneGraph 24 g) i := by
    ext z
    rw [mem_image,hood_mem,hits]
    exact ⟨fun ⟨a,_,e⟩ => ⟨a.val,a.isLt,congrArg Fin.val e⟩,
      fun ⟨k,hk,e⟩ => ⟨⟨k,hk⟩,mem_univ _,Fin.ext e⟩⟩
  have ij : Function.Injective F := by
    have eq : (univ.image F).card = (univ : Finset (Fin D.degree)).card := by
      rw [im,card_univ,Fintype.card_fin];exact count
    have h := injOn_of_card_image_eq eq
    exact fun _ _ e => h (mem_univ _) (mem_univ _) e
  let S := {x : Vertex // x.val<D.degree}
  let R := {x : Vertex // laneGraph 24 g i x=true}
  let f (x : S) : R := ⟨F ⟨x.val.val,x.property⟩,(hits _).mpr ⟨_,x.property,rfl⟩⟩
  have one : Function.Injective f := by
    intro x y e
    have t : F ⟨x.val.val,x.property⟩ = F ⟨y.val.val,y.property⟩ := congrArg Subtype.val e
    exact Subtype.ext (Fin.ext (congrArg (fun v : Fin D.degree => v.val) (ij t)))
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨j,hj,e⟩ := (hits _).mp y.property
    let x : S := ⟨⟨j,hj.trans lt⟩,hj⟩
    exact ⟨x,Subtype.ext (Fin.ext e)⟩
  let q : S ≃ R := Equiv.ofBijective f ⟨one,onto⟩
  refine ⟨q.extendSubtype,fun j hj => ?_⟩
  have val : (vertex j).val=j := Nat.mod_eq_of_lt (hj.trans lt)
  rw [Equiv.extendSubtype_apply_of_mem q (vertex j) (show (vertex j).val<D.degree by simpa only [val] using hj)]
  change dig D.forward (vertex j).val = _
  rw [val]
end
end T20.PackedCensus.PartialOrder
