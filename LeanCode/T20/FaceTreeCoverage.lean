import T20.FaceCutDomains
namespace T20.FaceQueue
open Routing
private theorem guarded {α} (p : Prop) [Decidable p] (k : Unit → Option α) (a : α) :
    (guard p >>= k) = some a ↔ p ∧ k () = some a := by by_cases h : p <;> simp [guard,h]
def hits (A : Fin 54 → Fin 64) (cs : List Nat) := ∃ c ∈ cs, Fits A c
def matched (A : Fin 54 → Fin 64) (g ad j : Nat) :=
  let addr := bytes ad (stride*j) stride
  bytes addr 0 4 = g ∧ Fits A (bytes addr 18 108)

theorem parse_domain (A : Fin 54 → Fin 64) (g base d stop ad : Nat) (fuel : Nat) (cs : List Nat) (p l out : Nat)
    (h : parseTree g base d stop ad fuel cs p l = some out) (small : ∀ c ∈ cs, c<2^(8*108)) :
    l ≤ out ∧ (hits A cs → ∃ j,l ≤ j ∧ j<out ∧ matched A g ad j) := by
  induction fuel generalizing cs p l with
  | zero =>
    cases cs with
    | nil =>
      simp only [parseTree] at h
      split at h <;> simp_all [hits]
    | cons => simp [parseTree] at h
  | succ fuel ih =>
    cases cs with
    | nil =>
      simp only [parseTree] at h
      split at h <;> simp_all [hits]
    | cons c more =>
      have a : c<2^(8*108) := small c (by simp)
      have tail : ∀ c ∈ more, c<2^(8*108) := fun x hx => small x (by simp [hx])
      by_cases tag : bytes d p 1 = 0
      · simp only [parseTree,guarded,beq_iff_eq,tag,ite_true,Bool.and_eq_true_iff,decide_eq_true_eq] at h
        obtain ⟨_,_,book,rest⟩ := h
        obtain ⟨hl,select⟩ := ih more _ (l+1) rest tail
        refine ⟨by omega,?_⟩
        rintro ⟨x,hx,fit⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨l,le_rfl,hl,book.1.1.1.1,book.2 ▸ fit⟩
        · obtain ⟨j,lo,hi,found⟩ := select ⟨x,hx,fit⟩
          exact ⟨j,by omega,hi,found⟩
      · simp only [parseTree,guarded,beq_iff_eq,if_neg tag,Bool.and_eq_true_iff,decide_eq_true_eq] at h
        obtain ⟨_,⟨⟨⟨_,he⟩,_⟩,_⟩,rest⟩ := h
        let e : Fin 54 := ⟨bytes d (p+1) 1,he⟩
        let v := bytes d (p+2) 1
        have hv : v<256 := CAP.slot_lt 8 d (p+2)
        have lo := (put_slots c (2*e.val) v a (by omega) hv).1
        have hi := (put_slots c (2*e.val+1) v a (by omega) hv).1
        obtain ⟨hl,select⟩ := ih _ _ l rest (by simp only [List.mem_cons]; rintro x (rfl|rfl|hx); exact lo; exact hi; exact tail x hx)
        refine ⟨hl,fun ⟨x,hx,fit⟩ => select ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases covers_children A x e v a hv fit with q | q
          · exact ⟨_,List.mem_cons_self,q⟩
          · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,q⟩
        · exact ⟨x,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),fit⟩

theorem tree_covers (A : Fin 54 → Fin 64) (g base d stop ad fuel p l out : Nat)
    (ok : parseTree g base d stop ad fuel [topCuts] p l = some out) :
    ∃ j,l ≤ j ∧ j<out ∧ matched A g ad j :=
  (parse_domain A _ _ _ _ _ _ _ _ _ _ ok (by simp; decide +kernel)).2 ⟨_,by simp,fits_top A⟩
#print axioms tree_covers
end T20.FaceQueue
