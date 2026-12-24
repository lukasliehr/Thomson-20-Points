import T20.Five.Energy
import T20.SepCap
import T20.Five.Packing
open scoped RealInnerProductSpace
namespace T20.Five
open Finset
open T20.Dummy (extend)
noncomputable section

theorem at_most_four (h : archive.Valid) {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hu : T20.energy Y≤150.881568334) (n : V) (hn : ‖n‖=1) :
    (occupants Y n).card≤4 := by
  by_contra! many
  let s := occupants Y n
  have size : 5≤s.card := many
  have sep := Separation.cap0778 hy hs hu
  have top (i : Fin 20) : ⟪n,Y i⟫≤0.99999 := by
    have pos : 0<(s.erase i).card := by
      have q := Finset.pred_card_le_card_erase (s:=s) (a:=i)
      omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
    obtain ⟨ne,hit⟩ := mem_erase.mp hj
    exact chord_small (hy.2 i) (hy.2 j) hn (mem_filter.mp hit).2 (sep i j ne.symm).le
  have card : s.card=5 := le_antisymm (at_most_five hy hn top (fun i j e => (sep i j e).le)) size
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  let A := s.erase p
  have four : A.card=4 := by rw [show A=s.erase p by rfl,card_erase_of_mem hp,card]
  let σ := Valence.order p A
  have mem (i : Fin 20) : σ i ∈ s ↔ i.val<5 := by
    have eq := Valence.first_order (show p∉A by simp [A]) i
    rw [four] at eq
    change σ i=p ∨ σ i ∈ s.erase p ↔ i.val≤4 at eq
    rw [mem_erase] at eq
    have w : σ i=p ∨ σ i≠p ∧ σ i ∈ s ↔ σ i ∈ s := by
      by_cases e : σ i=p <;> simp [e,hp]
    rw [w] at eq
    exact eq.trans (by omega)
  have perm : admissible (Y∘σ) := ⟨hy.1.comp σ.injective,fun i => hy.2 (σ i)⟩
  have cls : Classified (extend (Y∘σ) n) := by
    intro i ne
    cases i using Fin.cases with
    | zero => exact False.elim (ne rfl)
    | succ j =>
      change if j.val+1≤5 then 0.79≤⟪n,Y (σ j)⟫ else ⟪n,Y (σ j)⟫≤0.79
      split
      · exact (mem_filter.mp ((mem j).mpr (by omega))).2
      · exact le_of_not_ge fun e => (show ¬j.val<5 by omega)
          ((mem j).mp (mem_filter.mpr ⟨mem_univ _,e⟩))
  have q := archive.bound_energy perm (Valence.stationarity hs σ) hn
    (fun i j e => (sep _ _ (σ.injective.ne e)).le)
    (fun i => (top (σ i)).trans_eq h.top.symm) cls h
  rw [Valence.order_energy] at q
  linarith only [q,hu,reward]

def FiveCap := ∀ Y : Config, admissible Y → stationary Y → T20.energy Y≤150.881568334 →
  ∀ n : V, ‖n‖=1 → (occupants Y n).card≤4
#print axioms at_most_four
end
end T20.Five
