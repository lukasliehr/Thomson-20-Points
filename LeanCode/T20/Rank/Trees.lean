import T20.Rank.Stream
namespace T20.Rank
open Routing FaceQueue CAP
noncomputable section
abbrev Bins := Fin 54 → Fin 64
def hits (a : Bins) (cs : List Nat) := ∃ c ∈ cs, Fits a c
def TreeHit (a : Bins) (f : Fin 5) (j : Nat) : Prop :=
  let w := rawEntry f j
  (code w=79 ∧ Fits a (box w)) ∨ (priced w ∧ Fits a (domain w))

def walk (f : Fin 5) : Nat → Nat → List Nat → Bool
  | 0, _, cs => cs.isEmpty
  | _+1, _, [] => false
  | n+1, j, c::cs =>
    frcN (rawEntry f j) fun w => c == box w &&
    if code w=66 then axis w < 54 && arg w < 256 &&
      walk f n (j+1) (put c (2*axis w+1) (arg w) :: put c (2*axis w) (arg w) :: cs)
    else (code w==76 || code w==72 || code w==79) && walk f n (j+1) cs

private theorem bound_box (w : Nat) : box w < 2^(8*108) := by
  have h : box w ≤ (1 <<< (8*108))-1 := Nat.and_le_right
  rw [Nat.one_shiftLeft] at h
  exact lt_of_le_of_lt h (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
private theorem force_nat {α} (n) (k : Nat → α) : frcN n k = k n := rfl

theorem walk_sound (f : Fin 5) (a : Bins) (n j : Nat) (cs : List Nat)
    (ok : walk f n j cs=true) (fit : hits a cs) : ∃ k, j≤k ∧ k < j+n ∧ TreeHit a f k := by
  induction n generalizing j cs with
  | zero =>
    cases cs <;> simp [walk,hits] at ok fit
  | succ n ih =>
    cases cs with
    | nil => simp [hits] at fit
    | cons c cs =>
      simp only [walk,force_nat,Bool.and_eq_true,beq_iff_eq] at ok
      let w := rawEntry f j
      have ce : c = box w := ok.1
      by_cases branch : code w=66
      · rw [if_pos branch] at ok
        obtain ⟨⟨he,hv⟩,more⟩ := Bool.and_eq_true_iff.mp ok.2 |> fun h => And.intro (Bool.and_eq_true_iff.mp h.1) h.2
        let e : Fin 54 := ⟨axis w,of_decide_eq_true he⟩
        have active : hits a (put c (2*axis w+1) (arg w)::put c (2*axis w) (arg w)::cs) := by
          obtain ⟨b,mb,fb⟩ := fit
          rcases List.mem_cons.mp mb with eq|rest
          · subst b
            rcases covers_children a c e (arg w) (ce ▸ bound_box w) (of_decide_eq_true hv) fb with left|right
            · exact ⟨_,by simp [e],left⟩
            · exact ⟨_,by simp [e],right⟩
          · exact ⟨b,by simp [rest],fb⟩
        obtain ⟨k,hl,hu,hit⟩ := ih _ _ more active
        exact ⟨k,by omega,by omega,hit⟩
      · rw [if_neg branch] at ok
        obtain ⟨good,more⟩ := Bool.and_eq_true_iff.mp ok.2
        obtain ⟨b,m,fb⟩ := fit
        rcases List.mem_cons.mp m with eq|rest
        · subst b
          have fc : Fits a (box w) := ce ▸ fb
          refine ⟨j,le_rfl,by omega,?_⟩
          change (code w=79 ∧ Fits a (box w)) ∨ (priced w ∧ Fits a (domain w))
          have ctl : code w=76 ∨ code w=72 ∨ code w=79 := by simpa [Bool.or_eq_true,or_assoc] using good
          rcases ctl with h|h|h
          · exact Or.inr ⟨Or.inr (Or.inl h),by simpa [domain,h] using fc⟩
          · exact Or.inr ⟨Or.inr (Or.inr h),by simpa [domain,h] using fc⟩
          · exact Or.inl ⟨h,fc⟩
        · obtain ⟨k,hl,hu,hit⟩ := ih _ _ more ⟨b,rest,fb⟩
          exact ⟨k,by omega,by omega,hit⟩
#print axioms walk_sound
end
end T20.Rank
