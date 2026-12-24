import T20.FaceHullBins
import CAP.Core.PackedLemmas
namespace T20.FaceQueue
open Finset Routing
def Fits (a : Fin 54 → Fin 64) (c : Nat) : Prop :=
  ∀ e : Fin 54, bytes c (2*e.val) 1 ≤ (a e).val ∧ (a e).val < bytes c (2*e.val+1) 1

private theorem oneLane (i v : Nat) (hi : i < 108) :
    CAP.packSum 8 108 (fun j => if j=i then v else 0) = v*2^(8*i) := by
  simp [CAP.packSum,ite_mul,mem_range.mpr hi]
private theorem rep (c i v : Nat) (hc : c<2^(8*108)) (hi : i<108) :
    put c i v = CAP.packSum 8 108 (fun j => if j=i then v else CAP.slot 8 c j) := by
  let old := CAP.slot 8 c i
  have hle (j : Nat) (_ : j<108) : (if j=i then old else 0) ≤ CAP.slot 8 c j := by split <;> simp_all [old]
  change c - ((old:Nat) <<< (8*i)) + (v <<< (8*i)) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,← oneLane i old hi,← oneLane i v hi]
  nth_rw 1 [← CAP.packSum_slot 8 108 c hc]
  rw [CAP.packSum_sub _ _ _ _ hle,← CAP.packSum_add]
  apply CAP.packSum_congr
  intro j _
  by_cases hh : j=i <;> simp [hh,old]

theorem put_slots (c i v : Nat) (hc : c<2^(8*108)) (hi : i<108) (hv : v<256) :
    put c i v < 2^(8*108) ∧ ∀ j<108, bytes (put c i v) j 1 = if j=i then v else bytes c j 1 := by
  let f := fun j => if j=i then v else CAP.slot 8 c j
  have hf (j : Nat) (_ : j<108) : f j < 2^8 := by dsimp [f]; split <;> first | exact hv | exact CAP.slot_lt _ _ _
  rw [rep c i v hc hi]
  exact ⟨CAP.packSum_lt 8 108 f hf,fun j hj => CAP.slot_packSum _ _ f hf _ hj⟩

theorem covers_children (a : Fin 54 → Fin 64) (c : Nat) (f : Fin 54) (v : Nat)
    (hc : c<2^(8*108)) (hv : v<256) (fit : Fits a c) :
    Fits a (put c (2*f.val) v) ∨ Fits a (put c (2*f.val+1) v) := by
  have hl := put_slots c (2*f.val) v hc (by omega) hv
  have hh := put_slots c (2*f.val+1) v hc (by omega) hv
  by_cases h : v ≤ (a f).val
  · left
    intro e
    rw [hl.2 _ (by omega),hl.2 _ (by omega),if_neg (by omega : 2*e.val+1≠2*f.val)]
    by_cases ef : e=f
    · subst e; simp only [if_pos rfl]; exact ⟨h,(fit f).2⟩
    · rw [if_neg (by intro eq; apply ef; apply Fin.ext; omega : 2*e.val≠2*f.val)]; exact fit e
  · right
    intro e
    rw [hh.2 _ (by omega),hh.2 _ (by omega),if_neg (by omega : 2*e.val≠2*f.val+1)]
    by_cases ef : e=f
    · subst e; simp only [if_pos rfl]; exact ⟨(fit f).1,lt_of_not_ge h⟩
    · rw [if_neg (by intro eq; apply ef; apply Fin.ext; omega : 2*e.val+1≠2*f.val+1)]; exact fit e

theorem fits_top (a : Fin 54 → Fin 64) : Fits a topCuts := by
  have h : ∀ e : Fin 54, bytes topCuts (2*e.val) 1 = 0 ∧ bytes topCuts (2*e.val+1) 1 = 64 := by decide +kernel
  intro e; rw [(h e).1,(h e).2]; exact ⟨Nat.zero_le _,(a e).isLt⟩

theorem intersects_levels (A : Fin 54 → Fin 64) (c : Nat) (fits : Fits A c) (e : Fin 54) (l : FaceBinning.Level)
    (above : 2 ≤ (A e).val) :
    let k := FaceBinning.lower l (A e)
    max 2 (bytes c (2*e.val) 1) < (k+1)*FaceBinning.step l ∧ k*FaceBinning.step l < bytes c (2*e.val+1) 1 := by
  obtain ⟨_,_,_,_,_,_,ka,ak⟩ := FaceBinning.grids l (A e)
  exact ⟨(max_le above (fits e).1).trans_lt ak,ka.trans_lt (fits e).2⟩
#print axioms covers_children
end T20.FaceQueue
