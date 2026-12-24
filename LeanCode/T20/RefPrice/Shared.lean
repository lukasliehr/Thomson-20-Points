import T20.RefPrice.Edges
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)


def phi (p x y : R) :=
  let h := R.nat 1+p-x-y
  h-Circuit.frac (1/3)*h^2+Circuit.frac (1/16)*(x-y)^2

theorem phi_at (W : Certificate) (Y : Config) (t : T) (p x y : R) :
    value W Y t (phi p x y) = TwoFace.phi (1/3) (1/16)
      (value W Y t p) (value W Y t x) (value W Y t y) := by
  simp only [value,TwoFace.phi,phi,R.val_mul,R.val_sub,R.val_add,R.val_pow,
    Circuit.frac_val,R.val_nat,Nat.cast_one,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]

def contribution (W : Certificate) (t : T) (e : Edge) (s : Bool) :=
  let a := which t (label e.i e.j)
  let b := which t (between e.i (e.vertex s))
  let c := which t (between e.j (e.vertex s))
  weightR e a * phi (U W t a) (U W t b) (U W t c)

theorem contribute {q : Task} {e : Edge} {t : T} (ok : enabled q e) (s : Bool)
    (h : alignedEdge t e s = true) (W : Certificate) (Y : Config) :
    value W Y t (contribution W t e s) = gain W Y e s := by
  simp only [alignedEdge,Bool.and_eq_true] at h
  have ht : triangle mask0 (sourcePerm e.i) (sourcePerm e.j) (sourcePerm (e.vertex s)) := by
    cases s
    · exact ok.2.2.1
    · exact ok.2.2.2.1
  have u : e.i ≠ e.vertex s := fun eq => ht.2.2.1 (congrArg sourcePerm eq.symm)
  have v : e.j ≠ e.vertex s := fun eq => ht.2.1 (congrArg sourcePerm eq)
  have p : value W Y t (U W t (which t (label e.i e.j))) = product Y e.i e.j := by
    rw [uval,show key t (which t (label e.i e.j)) = label e.i e.j from beq_iff_eq.mp h.1.1,
      raw,consistent _ _ ok.1]
  unfold contribution
  rw [show ∀ x y, value W Y t (x*y) = value W Y t x * value W Y t y from fun x y => R.val_mul x y _ _ _,
      weight_eval,indexed h.1.1,phi_at,p,phys u h.1.2,phys v h.2]
  rfl

variable {N : ℕ} [NeZero N]

def includeSide (W : Certificate) (t : T) (e : Edge) (s : Bool) (x : R) :=
  if e.whereAt s=t then x + contribution W t e s else x

def sides (W : Certificate) (t : T) (E : Fin N → Edge) : ℕ → R
  | 0 => R.nat 0
  | j+1 => let e := E (Fin.ofNat N j)
           includeSide W t e true (includeSide W t e false (sides W t E j))

theorem add_side {q : Task} {e : Edge} (t : T) (s : Bool) (ok : enabled q e)
    (h : alignedEdge (e.whereAt s) e s = true) (W : Certificate) (Y : Config) (x : R) :
    value W Y t (includeSide W t e s x) =
    value W Y t x + if e.whereAt s=t then gain W Y e s else 0 := by
  unfold includeSide
  split_ifs with eq
  · subst t
    rw [←contribute ok s h]
    exact R.val_add ..
  · rw [add_zero]

theorem edges_shared {q : Task} {E : Fin N → Edge} (ok : ∀ j,enabled q (E j)) (h : edgeOK E)
    (W : Certificate) : Shared q W (fun t => sides W t E N) := by
  intro Y hy hull box
  let f (e : Edge) := gain W (relabel Y) e false + gain W (relabel Y) e true
  have aux (n : ℕ) : ∑ t, value W (relabel Y) t (sides W t E n) =
      ∑ j ∈ range n, f (E (Fin.ofNat N j)) := by
    induction n with
    | zero => simp [sides,value]
    | succ n ih =>
      simp only [sides,add_side _ _ (ok _) (h _ true),add_side _ _ (ok _) (h _ false),
        sum_add_distrib,ih,sum_range_succ]
      simp [f,add_assoc]
  rw [aux]
  exact sum_nonneg (fun _ _ => side_bound (ok _) W hy hull box)

#print axioms edges_shared
end
end T20.ReferenceStage.Price
