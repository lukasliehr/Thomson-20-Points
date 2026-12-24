import T20.Chamber.PairProof
import T20.Chamber.Arcs0
import T20.Chamber.Arcs1
import T20.Chamber.Factors0
import T20.Chamber.Factors1
namespace T20.Chamber.Price
open CaseGeometry Finset
noncomputable section

namespace Edge
def vertex (e : Edge) (b : Bool) := if b then e.l else e.k
def choice (e : Edge) (b : Bool) := if b then e.b else e.a
def whereAt (e : Edge) (b : Bool) : Fin 1140 :=
  let v := vertex e b
  Fin.ofNat 1140 (if v<e.i then Octa.lexRank v e.i e.j else
     if v<e.j then Octa.lexRank e.i v e.j else Octa.lexRank e.i e.j v)

def amount (W : Certificate) (Y : Config) (e : Edge) (b : Bool) :=
  e.weight (W.argument Y (label e.i e.j)) *
    TwoFace.phi (rate (choice e b)) (lossRate (choice e b))
      (product Y e.i e.j) (product Y e.i (vertex e b)) (product Y e.j (vertex e b))

def attached {N : ℕ} (W : Certificate) (E : Fin N → Edge) (Y : Config) (t : Fin 1140) :=
  ∑ j, ((if whereAt (E j) false=t then amount W Y (E j) false else 0)+
        (if whereAt (E j) true=t then amount W Y (E j) true else 0))

theorem account {N : ℕ} (W : Certificate) (E : Fin N → Edge) (Y : Config) :
    ∑ t,attached W E Y t = ∑ j, price W (E j) Y := by
  unfold attached
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [sum_add_distrib,price,amount,choice,vertex,mul_add]
end Edge

/-- One functional polynomial inequality per labelled triple. -/
def Triples {N : ℕ} (r : Row) (W : Certificate) (D : Matrices) (E : Fin N → Edge) :=
  ∀ Y : Config, Eligible r Y → RestrictedBox r Y → ∀ t,
    W.piece Y t + Edge.attached W E Y t ≤ (D.factors W Y).three Y t

theorem from_local {N : ℕ} {r : Row} {W : Certificate} {D : Matrices} {E : Fin N → Edge}
    (trace : D.cost*10^24 ≤ W.trace*2^92)
    (geometry : ∀ j,Edge.valid r (E j))
    (paired : ∀ p,Circuit.pairCheck D W p=true)
    (tri : Triples r W D E) : W.Balance r := by
  intro Y hy box
  have hv := (D.factors W Y).balance hy.1
  rw [Matrices.diagonal_eq D W hy.1,← Circuit.pair_total paired hy.1] at hv
  have sums := sum_le_sum (s:=univ) fun t _ => tri Y hy box t
  rw [sum_add_distrib,Edge.account] at sums
  have positive := sum_nonneg (s:=univ) fun j _ => Edge.nonnegative W (geometry j) hy box
  have tc : (D.cost:ℝ)*10^24 ≤ (W.trace:ℝ)*2^92 := by exact_mod_cast trace
  unfold Certificate.sumPieces
  linarith only [hv,sums,positive,tc]

structure LocalChecks : Prop where
  price0 : ∀ p,Circuit.pairCheck Source0.data book0 p=true
  price1 : ∀ p,Circuit.pairCheck Source1.data book1 p=true
  pieces0 : Triples 0 book0 Source0.data Source0.edges
  pieces1 : Triples 1 book1 Source1.data Source1.edges

theorem LocalChecks.finish (c : LocalChecks) : Balances :=
  ⟨from_local Source0.traceFits Source0.geometric c.price0 c.pieces0,
    from_local Source1.traceFits Source1.geometric c.price1 c.pieces1⟩

#print axioms LocalChecks.finish
end
end T20.Chamber.Price
