import T20.Chamber.TriEdge
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

variable {N : ℕ} [NeZero N]

def edgeOK (E : Fin N → Edge) :=
  ∀ j, ∀ b, alignedEdge ((E j).whereAt b) (E j) b = true

def addEdge (W : Certificate) (t : T) (e : Edge) (s : Bool) (x : R) :=
  if e.whereAt s=t then x + paymentR W t e s else x

def sides (W : Certificate) (t : T) (E : Fin N → Edge) : ℕ → R
  | 0 => R.nat 0
  | j+1 => let e := E (Fin.ofNat N j)
           addEdge W t e true (addEdge W t e false (sides W t E j))

theorem add_value {r : Chamber.Row} {e : Edge} (t : T) (s : Bool) (ok : e.valid r)
    (h : alignedEdge (e.whereAt s) e s = true) (W : Certificate) (Y : Config) (x : R) :
    value W Y t (addEdge W t e s x) =
    value W Y t x + if e.whereAt s=t then e.amount W Y s else 0 := by
  unfold addEdge
  split_ifs with eq
  · subst t
    rw [←paymentR_value ok s h]
    exact R.val_add .. 
  · rw [add_zero]

theorem sides_value {r : Chamber.Row} {E : Fin N → Edge} (ok : ∀ j,(E j).valid r)
    (h : edgeOK E) (W : Certificate) (Y : Config) (t : T) :
    value W Y t (sides W t E N) = Edge.attached W E Y t := by
  let f (e : Edge) := (if e.whereAt false=t then e.amount W Y false else 0)+
      (if e.whereAt true=t then e.amount W Y true else 0)
  have q (n : ℕ) : value W Y t (sides W t E n) = ∑ j ∈ range n,f (E (Fin.ofNat N j)) := by
    induction n with
    | zero => simp [value,sides]
    | succ n ih =>
      rw [sides,add_value t true (ok _) (h _ true),add_value t false (ok _) (h _ false),
        ih,sum_range_succ,add_assoc]
  rw [q]
  simp only [← Fin.sum_univ_eq_sum_range,Fin.ofNat,Nat.mod_eq_of_lt,Fin.isLt]
  rfl

#print axioms sides_value
end
end T20.Chamber.Price.Tri
