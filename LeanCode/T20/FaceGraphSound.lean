import T20.FaceGraph
import Mathlib.Tactic
namespace T20.FaceGraph
open Routing
noncomputable section
private theorem frcEq {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl
private theorem point {p : Nat → Bool} {n lo i : Nat} (h : Pair.walkPairs p n lo = true) (hl : lo ≤ i) (hu : i < lo+n) : p i = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    have p := Bool.and_eq_true_iff.mp h
    by_cases e : i=lo
    · simpa [e] using p.1
    · exact ih p.2 (by omega) (by omega)

theorem checked {m : Mesh} (ok : check m=true) :
    (∀ e : Fin 54,edgeOK m e=true) ∧ (∀ h : Fin 190,pairOK m h=true) ∧
    (∀ f : Fin 36,faceOK m f=true) ∧ ∀ o : Fin 108,occurrenceOK m o=true := by
  simp only [check,frcEq,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨e,p⟩,f⟩,o⟩ := ok
  exact ⟨fun i => point e (Nat.zero_le _) i.isLt,fun i => point p (Nat.zero_le _) i.isLt,
    fun i => point f (Nat.zero_le _) i.isLt,fun i => point o (Nat.zero_le _) i.isLt⟩

theorem common {m : Mesh} (ok : check m=true) (e : Fin 54) (k : Nat) :
    (adj m (left m e) k=true ∧ adj m (right m e) k=true) ↔
      k=third m (inv m e 0) ∨ k=third m (inv m e 1) := by
  have h := (checked ok).1 e
  simp only [edgeOK,frcEq,Bool.and_eq_true_iff,beq_iff_eq] at h
  have s := congrArg (fun v : Nat => v.testBit k) h.2
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow] at s
  change (_=true ∧ _=true) ↔ _
  unfold adj
  rw [← Bool.and_eq_true_iff,s]
  simp only [Bool.or_eq_true_iff,decide_eq_true_eq]
  tauto

theorem edgeFor {m : Mesh} (ok : check m=true) (i j : Fin 20) (ij : i<j) (edge : adj m i j=true) :
    ∃ e : Fin 54,left m e = i.val ∧ right m e=j.val := by
  have rankMax : ∀ i j : Fin 20,i<j → Pair.rankOf i.val j.val<190 := by decide +kernel
  let h : Fin 190 := ⟨_,rankMax i j ij⟩
  have p := (checked ok).2.1 h
  have fi : Pair.firstLabel h.val=i.val := (Pair.endpoint_order i j ij).1
  have se : Pair.secondLabel h.val=j.val := (Pair.endpoint_order i j ij).2
  simp only [pairOK,frcEq,fi,se] at p
  change (if Routing.bytes m.rankId h 1=0 then !adj m i j else _) = true at p
  split at p
  · simp [edge] at p
  · rename_i ne
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at p
    obtain ⟨⟨⟨up,_⟩,a⟩,b⟩ := p
    exact ⟨⟨bytes m.rankId h 1 -1,by omega⟩, by simpa [h,(Pair.endpoint_order i j ij).1] using a,
      by simpa [h,(Pair.endpoint_order i j ij).2] using b⟩

theorem every_triangle {m : Mesh} (ok : check m=true) (i j k : Fin 20) (ij : i<j)
    (hij : adj m i j=true) (hik : adj m i k=true) (hjk : adj m j k=true) :
    ∃ e : Fin 54,left m e=i.val ∧ right m e=j.val ∧ ∃ s : Fin 2,third m (inv m e s)=k.val := by
  obtain ⟨e,ei,ej⟩ := edgeFor ok _ _ ij hij
  have h := (common ok e k).1 ⟨ei ▸ hik,ej ▸ hjk⟩
  refine ⟨e,ei,ej,?_⟩
  rcases h with a|a
  · exact ⟨0,a.symm⟩
  · exact ⟨1,a.symm⟩
#print axioms every_triangle
end
end T20.FaceGraph
