import T20.Rank.TreeChecks
import T20.Rank.Prefix
import T20.Rank.IntersectionsData
namespace T20.Rank
open Routing FaceQueue
noncomputable section
def openBox (i : Fin 96) := bytes openWords (108*i.val) 108
def openId (i : Fin 96) := pendingEvents[i.val]!
def pick (i j : Fin 96) := bytes picks (i.val*96+j.val) 1
def lo (c : Nat) (e : Fin 54) := bytes c (2*e.val) 1
def hi (c : Nat) (e : Fin 54) := bytes c (2*e.val+1) 1
def meetOK (i j : Fin 96) : Prop :=
  let x := openBox i; let y := openBox j; let b := pick i j
  if h : b<68 then
    let r := intersectionAt ⟨b,h⟩
    r.1=i.val ∧ r.2.1=j.val ∧ ∀ e : Fin 54,
      lo r.2.2 e = max (lo x e) (lo y (edgeMap 0 e)) ∧
      hi r.2.2 e = min (hi x e) (hi y (edgeMap 0 e))
  else
    let e := Fin.ofNat 54 (b-68)
    b < 122 ∧ (hi x e ≤ lo y (edgeMap 0 e) ∨ hi y (edgeMap 0 e) ≤ lo x e)
noncomputable instance (i j : Fin 96) : Decidable (meetOK i j) := by unfold meetOK; dsimp only; split <;> infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 60000
theorem open_names : ∀ i : Fin 96, box (rawEntry 2 (openId i))=openBox i := by decide +kernel

private theorem at_open {j : Nat} (h : j ∈ pendingEvents) : ∃ p : Fin 96, openId p=j := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
  have bound : k < 96 := by simpa only [show pendingEvents.length=96 by decide +kernel] using hk
  exact ⟨⟨k,bound⟩,by change pendingEvents[k]! = j; exact (getElem!_pos pendingEvents k hk).trans he⟩

theorem decode_open {A : Bins} {j : Nat} (bound : j<eventCount 2) (op : code (rawEntry 2 j)=79) (hit : Fits A (box (rawEntry 2 j))) :
    ∃ p : Fin 96, Fits A (openBox p) := by
  obtain ⟨p,eq⟩ := at_open ((exact_opens ⟨j,bound⟩).mp op)
  exact ⟨p,by rw [← open_names,eq]; exact hit⟩

theorem intersection (i j : Fin 96) (valid : meetOK i j) (A : Bins)
    (a : Fits A (openBox i)) (b : Fits (twin 0 A) (openBox j)) :
    ∃ r : Fin 68, Fits A (intersectionAt r).2.2 := by
  have coord (e) : lo (openBox j) (edgeMap 0 e) ≤ (A e).val ∧ (A e).val < hi (openBox j) (edgeMap 0 e) := by
    simpa only [lo,hi,twin,Function.comp_apply,invol] using b (edgeMap 0 e)
  unfold meetOK at valid
  dsimp only at valid
  by_cases h : pick i j<68
  · rw [dif_pos h] at valid
    refine ⟨⟨pick i j,h⟩,?_⟩
    intro e
    change lo _ e ≤ (A e).val ∧ (A e).val < hi _ e
    rw [(valid.2.2 e).1,(valid.2.2 e).2]
    exact ⟨max_le (a e).1 (coord e).1,lt_min (a e).2 (coord e).2⟩
  · rw [dif_neg h] at valid
    let e := Fin.ofNat 54 (pick i j-68)
    have h1 : lo (openBox i) e ≤ (A e).val ∧ (A e).val < hi (openBox i) e := a e
    have h2 := coord e
    rcases valid.2 with le|le
    · exact False.elim (not_lt_of_ge (le.trans h2.1) h1.2)
    · exact False.elim (not_lt_of_ge (le.trans h1.1) h2.2)
#print axioms intersection
end
end T20.Rank
