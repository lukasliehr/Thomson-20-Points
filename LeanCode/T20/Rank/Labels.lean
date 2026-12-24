import T20.Rank.Prefix
import T20.GeometryValSort
import T20.HullRelabel
namespace T20.Rank
open CaseGeometry FaceBinning TerminalDomain Routing
noncomputable section
def mask (t : Fin 2) := if t=0 then mask3 else mask4
def vmap (t : Fin 2) (i : Label) : Label := Fin.ofNat 20 (bytes (vertexPermWord t) i.val 1)
def left (t : Fin 2) (e : Fin 54) : Label := Fin.ofNat 20 (bytes (edgeWords t) (2*e.val) 1)
def right (t : Fin 2) (e : Fin 54) : Label := Fin.ofNat 20 (bytes (edgeWords t) (2*e.val+1) 1)
set_option maxRecDepth 80000
set_option maxHeartbeats 0
theorem header : ∀ t : Fin 2, graph6 (bytes (stream (pf t)) 0 34) = some (graphKey (mask t)) := by decide +kernel
theorem mask_ready : ∀ t : Fin 2, Pair.FitsRows (mask t) ∧
    (∀ i, vmap t (vmap t i)=i) ∧ (∀ i j, adjacent (mask t) i j = adjacent (mask t) (vmap t i) (vmap t j)) ∧
    (∀ e, left t e < right t e ∧ adjacent (mask t) (left t e) (right t e)=true) ∧
    (∀ i j : Label, i<j → (adjacent (mask t) i j=true ↔ ∃ e, left t e=i ∧ right t e=j)) ∧
    ∀ e, (vmap t (left t e)=left t (edgeMap t e) ∧ vmap t (right t e)=right t (edgeMap t e)) ∨
         (vmap t (left t e)=right t (edgeMap t e) ∧ vmap t (right t e)=left t (edgeMap t e)) := by
  unfold Pair.FitsRows
  decide +kernel
def relabel (t : Fin 2) : Equiv.Perm Label := ⟨vmap t,vmap t,(mask_ready t).2.1,(mask_ready t).2.1⟩
def edges (t : Fin 2) : EdgeList (mask t) :=
  ⟨left t,right t,fun e => ((mask_ready t).2.2.2.1 e).1,fun e => ((mask_ready t).2.2.2.1 e).2⟩

theorem hull_symm (t : Fin 2) {Y : Config} (h : Hull (mask t) Y) : Hull (mask t) (Y ∘ relabel t) :=
  h.relabel (mask_ready t).1 (mask_ready t).1 (relabel t) (mask_ready t).2.2.1

private theorem bin_eq {x y : ℝ} {hx : 5921/20000 ≤ x} {hy : 5921/20000 ≤ y} (h : x=y) : bin x hx = bin y hy := by subst y; rfl

theorem bin_symm (t : Fin 2) {Y : Config} (h : Hull (mask t) Y) :
    assignment (hull_symm t h) (edges t) = twin t (assignment h (edges t)) := by
  funext e
  have pr : product (Y ∘ relabel t) ((edges t).left e) ((edges t).right e) =
      product Y ((edges t).left (edgeMap t e)) ((edges t).right (edgeMap t e)) := by
    change inner ℝ (Y (vmap t (left t e))) (Y (vmap t (right t e))) = inner ℝ (Y (left t (edgeMap t e))) (Y (right t (edgeMap t e)))
    rcases (mask_ready t).2.2.2.2.2 e with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,real_inner_comm]
  exact bin_eq (hx:=(edgeBand (hull_symm t h) (edges t) e).1) (hy:=(edgeBand h (edges t) (edgeMap t e)).1) pr

#print axioms bin_symm
end
end T20.Rank
