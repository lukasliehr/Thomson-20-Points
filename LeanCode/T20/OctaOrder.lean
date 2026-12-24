import T20.OctaComparison
namespace T20.Octa.Order
open Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

abbrev P := Fin 20 × Fin 20
abbrev T := Fin 20 × Fin 20 × Fin 20
abbrev Slot := Fin 20 ⊕ (Fin 190 × Fin 6) ⊕ (Fin 1140 × Fin 6)

def pairBytes : Nat := fileSlice% "work/terminal-polys/sum-order.bin" 0 380
def rankBytes : Nat := fileSlice% "work/terminal-polys/sum-order.bin" 380 16000
def pair (p : Fin 190) : P :=
  (Fin.ofNat 20 (Routing.bytes pairBytes (2*p.val) 1),Fin.ofNat 20 (Routing.bytes pairBytes (2*p.val+1) 1))
def repeated (a b : Fin 20) : Fin 6 → T := ![(a,a,b),(a,b,a),(b,a,a),(b,b,a),(b,a,b),(a,b,b)]
def distinct (a b c : Fin 20) : Fin 6 → T := ![(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
def visit : Slot → T
  | .inl a => (a,a,a)
  | .inr (.inl (p,k)) => repeated (pair p).1 (pair p).2 k
  | .inr (.inr (t,k)) => distinct (coords t).1 (coords t).2.1 (coords t).2.2 k
def rank (t : T) :=
  Routing.bytes rankBytes (2*(400*t.1.val+20*t.2.1.val+t.2.2.val)) 2
def number : Slot → Nat
  | .inl a => a.val
  | .inr (.inl (p,k)) => 20+6*p.val+k.val
  | .inr (.inr (t,k)) => 1160+6*t.val+k.val

private theorem number_inj : Function.Injective number := by
  intro x y e
  rcases x with a|⟨p,k⟩|⟨t,k⟩ <;> rcases y with b|⟨p',k'⟩|⟨t',k'⟩ <;> simp only [number] at e
  all_goals try have := k.isLt
  all_goals try have := k'.isLt
  all_goals try have := p.isLt
  all_goals try have := p'.isLt
  all_goals try have := a.isLt
  all_goals try have := b.isLt
  all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
  all_goals first | exact ⟨by omega,by omega⟩ | omega

private theorem singles : ∀ a : Fin 20, rank (visit (.inl a)) = number (.inl a) := by decide +kernel
private theorem doubles : ∀ p : Fin 190, ∀ k : Fin 6, rank (visit (.inr (.inl (p,k)))) = number (.inr (.inl (p,k))) := by decide +kernel
private theorem triples : ∀ t : Fin 1140, ∀ k : Fin 6, rank (visit (.inr (.inr (t,k)))) = number (.inr (.inr (t,k))) := by decide +kernel

private theorem identifies (s : Slot) : rank (visit s) = number s := by
  rcases s with a|⟨p,k⟩|⟨t,k⟩
  · exact singles a
  · exact doubles p k
  · exact triples t k

theorem bijective : Function.Bijective visit :=
  (Fintype.bijective_iff_injective_and_card visit).mpr ⟨fun a b h => number_inj ((identifies a).symm.trans ((congrArg rank h).trans (identifies b))),by simp [Slot,T]⟩

theorem regroup (f : T → ℝ) :
    (∑ a : Fin 20, ∑ b : Fin 20, ∑ c : Fin 20,f (a,b,c)) =
      (∑ a : Fin 20,f (a,a,a)) + ((∑ p : Fin 190, ∑ k : Fin 6,f (repeated (pair p).1 (pair p).2 k)) +
      (∑ t : Fin 1140, ∑ k : Fin 6,f (distinct (coords t).1 (coords t).2.1 (coords t).2.2 k))) := by
  let e := Equiv.ofBijective visit bijective
  have h := e.sum_comp f
  simpa only [Fintype.sum_sum_type,Fintype.sum_prod_type,Equiv.ofBijective_apply,visit,e] using h.symm

#print axioms regroup
end
end T20.Octa.Order
