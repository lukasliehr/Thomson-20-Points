import T20.Rank.Trees
namespace T20.Rank
open Routing FaceQueue
noncomputable section
def pf (t : Fin 2) : Fin 5 := ⟨t.val,by omega⟩
def edgeMap (t : Fin 2) (e : Fin 54) := Fin.ofNat 54 (bytes (edgePermWord t) e.val 1)
theorem invol (t : Fin 2) (e : Fin 54) : edgeMap t (edgeMap t e)=e := by
  revert t e
  decide +kernel
def twin (t : Fin 2) (A : Bins) : Bins := A ∘ edgeMap t

def post (t : Fin 2) (w : Nat) : Nat :=
  let e := axis w; let s := 1-arg w; let v := extra w
  put (put (box w) (2*e+s) v) (2*(edgeMap t (Fin.ofNat 54 e)).val+s) v

def prefixFlow (t : Fin 2) (j : Nat) : Prop :=
  let f := pf t; let w := rawEntry f j
  (j=0 → box w=topCuts) ∧ code w=80 ∧ axis w<54 ∧ arg w<2 ∧ extra w<256 ∧
  post t w = (if j+1<eventCount f then box (rawEntry f (j+1)) else preBox t) ∧
  ∀ e : Fin 54, bytes (box w) (2*e.val) 2 = bytes (box w) (2*(edgeMap t e).val) 2
noncomputable instance (t) (j) : Decidable (prefixFlow t j) := by unfold prefixFlow; dsimp only; infer_instance
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem prefix_flow : ∀ t : Fin 2, ∀ j : Fin (eventCount (pf t)), prefixFlow t j := by decide +kernel

def constraint (a : Bins) (e : Fin 54) (s v : Nat) := if s=0 then v ≤ (a e).val else (a e).val < v

private theorem upd_iff (a : Bins) (c : Nat) (e : Fin 54) (s v : Nat) (hs : s<2) (hv : v<256) (hc : c<2^(8*108))
    (prior : Fits a c) : Fits a (put c (2*e.val+s) v) ↔ constraint a e s v := by
  have spec := (put_slots c (2*e.val+s) v hc (by omega) hv).2
  constructor
  · intro h
    have cut := h e
    have hl := spec (2*e.val) (by omega); have hh := spec (2*e.val+1) (by omega)
    rw [hl,hh] at cut
    interval_cases s <;> simp_all [constraint]
  · intro h q
    rw [spec _ (by omega),spec _ (by omega)]
    have old := prior q
    by_cases eq : q=e
    · subst q; interval_cases s <;> simp_all [constraint]
    · have ne := Fin.val_ne_of_ne eq
      rw [if_neg (by omega),if_neg (by omega)]; exact old

private theorem binBound (w : Nat) : box w<2^(8*108) := by
  have h : box w≤(1 <<< (8*108))-1 := Nat.and_le_right
  rw [Nat.one_shiftLeft] at h
  exact h.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
private theorem flip {a : Bins} {e s v} (hs : s<2) (h : ¬constraint a e s v) : constraint a e (1-s) v := by
  interval_cases s <;> simp_all [constraint]

theorem prefix_step (t : Fin 2) (w : Nat) (a : Bins) (c : code w=80) (he : axis w<54) (hs : arg w<2) (hv : extra w<256)
    (f : Fits a (box w)) (g : Fits (twin t a) (box w)) (bad : ¬Fits a (domain w)) (badg : ¬Fits (twin t a) (domain w)) :
    Fits a (post t w) ∧ Fits (twin t a) (post t w) := by
  let e : Fin 54 := Fin.ofNat 54 (axis w)
  have ee : e.val=axis w := Nat.mod_eq_of_lt he
  let s := arg w; let v := extra w
  let c' := put (box w) (2*e.val+(1-s)) v
  have no (u : Bins) (fu : Fits u (box w)) (bu : ¬Fits u (domain w)) : constraint u e (1-s) v := by
    apply flip hs
    intro z; apply bu; rw [domain,if_pos c,← ee]
    exact (upd_iff u _ e s v hs hv (binBound w) fu).mpr z
  have n1 := no a f bad; have n2 := no (twin t a) g badg
  have nc (u : Bins) (fu : Fits u (box w)) (v1 : constraint u e (1-s) v) (v2 : constraint u (edgeMap t e) (1-s) v) : Fits u (post t w) := by
    have sv : 1-s<2 := by omega
    have first : Fits u c' := (upd_iff u _ e _ v sv hv (binBound w) fu).mpr v1
    have small : c'<2^(8*108) := (put_slots _ _ _ (binBound w) (by have := e.isLt; omega) hv).1
    dsimp only [post]
    rw [show put (box w) (2*axis w+(1-arg w)) (extra w)=c' by dsimp [c',s,v]; rw [ee]]
    exact (upd_iff u c' (edgeMap t e) _ v sv hv small first).mpr v2
  refine ⟨nc a f n1 n2,nc (twin t a) g n2 ?_⟩
  simpa only [constraint,twin,Function.comp_apply,invol] using n1

def prefixCount (t : Fin 2) := eventCount (pf t)
def atStage (t : Fin 2) (j : Nat) := if j < prefixCount t then box (rawEntry (pf t) j) else preBox t

theorem prefix_survives (t : Fin 2) (a : Bins)
    (deny : ∀ j < prefixCount t, ¬Fits a (domain (rawEntry (pf t) j)) ∧ ¬Fits (twin t a) (domain (rawEntry (pf t) j))) :
    Fits a (preBox t) ∧ Fits (twin t a) (preBox t) := by
  have pn : 0<prefixCount t := by fin_cases t <;> decide
  have cover (j) (hj : j ≤ prefixCount t) : Fits a (atStage t j) ∧ Fits (twin t a) (atStage t j) := by
    induction j with
    | zero =>
      have q := prefix_flow t ⟨0,pn⟩
      rw [atStage,if_pos pn,q.1 rfl]
      exact ⟨fits_top _,fits_top _⟩
    | succ j ih =>
      have sub : j < prefixCount t := by omega
      have fs := ih sub.le
      rw [atStage,if_pos sub] at fs
      obtain ⟨_,tag,e,s,v,eq,_⟩ := prefix_flow t ⟨j,sub⟩
      have ns := deny j sub
      have res := prefix_step t _ a tag e s v fs.1 fs.2 ns.1 ns.2
      change post t _=atStage t (j+1) at eq
      rw [eq] at res; exact res
  simpa [atStage] using cover (prefixCount t) le_rfl
#print axioms prefix_survives
end
end T20.Rank
