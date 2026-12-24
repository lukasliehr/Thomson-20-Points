import T20.CensusProfileDelta
import T20.CensusSplitIndices
import T20.CensusRingBasic
namespace T20.PackedCensus.Abstract
open T20.Hull20 T20.CensusAssociation Finset
noncomputable section

theorem arc_card {G : AdjTable} {i a b : Vertex} {C : Vertex → Bool} {bit : Bool} {s r : Nat}
    (p : Equiv.Perm Vertex) (hr : r<20)
    (flag : ∀ j, (Nat.blt s (p.symm j).val && Nat.blt (p.symm j).val r) = innerArc G i a b C bit j) :
    (moved G i a b (fun z => C z == bit)).card = r-s-1 := by
  have mem (j : Vertex) : j ∈ moved G i a b (fun z => C z == bit) ↔ s < (p.symm j).val ∧ (p.symm j).val < r := by
    rw [mem_moved,show innerArc G i a b (fun z => C z == bit) true j = innerArc G i a b C bit j by simp [innerArc],←flag]
    simp only [Bool.and_eq_true,Nat.blt_eq]
  have z : (moved G i a b (fun z => C z == bit)).card = (Ioo s r).card := by
    apply card_bij (fun j _ => (p.symm j).val) (fun j hj => mem_Ioo.mpr ((mem j).mp hj))
      (fun _ _ _ _ he => p.symm.injective (Fin.ext he))
    intro k hk
    have bounds := mem_Ioo.mp hk
    let j : Vertex := ⟨k,bounds.2.trans hr⟩
    exact ⟨p j,(mem _).mpr (by simpa only [p.symm_apply_apply] using bounds),congrArg Fin.val (p.symm_apply_apply j)⟩
  simpa [Nat.card_Ioo] using z

theorem gap_allowed {G H : AdjTable} {i a b f : Vertex} {C : Vertex → Bool} {bit : Bool} {n s r : Nat}
    (nf : f.val=n) (iv : i≠f) (sym : ∀ x y,G x y=G y x) (loop : ∀ k,G k k=false) (dead : ∀ k,G k f=false)
    (p : Equiv.Perm Vertex) (hr : r<20) (cut : ActiveCut G i a b C)
    (flag : ∀ j, (Nat.blt s (p.symm j).val && Nat.blt (p.symm j).val r) = innerArc G i a b C bit j)
    (iso : Same (detached G n i a b C bit) H) (fit : Census.histAllowed (n+1) (Census.histogram H)=true) :
    Census.histAllowed (n+1) (childHist (Census.histogram G) (Census.degree G i) (Census.degree G a) (Census.degree G b) (r-s-1))=true := by
  have z := histogram_detached iv sym loop dead (switch_color cut bit)
  rw [arc_card p hr flag,change_color,nf] at z
  rw [←z,histogram_invariant iso]
  exact fit

theorem forward_index {p : Census.Code} (v : p.valid=true) {j : Nat} (hj : j<20) :
    (p.fn (vertex j)).val = dig p.fwd j := by
  have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Census.allV_sound v (vertex j))).1).1
  change (dig p.fwd (j%20))%20=_
  change Nat.blt (dig p.fwd (j%20)) 20=true at e
  rw [Nat.mod_eq_of_lt (Nat.blt_eq.mp e),Nat.mod_eq_of_lt hj]

end
end T20.PackedCensus.Abstract
