import T20.GlobalSplit
import CAP.Enum.ListSound
noncomputable section
open CAP.Enum
open scoped Classical
namespace T20.Hull20.Census
abbrev Graph := Nat
def allV (test : Vertex → Bool) : Bool :=
  allBelow (fun i => test (vertex i)) 20

theorem allV_sound {f : Vertex → Bool} (h : allV f = true) (i : Vertex) : f i = true := by
  simpa [vertex, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

def allPairs (test : Vertex → Vertex → Bool) : Bool := allV fun i => allV (test i)

theorem allPairs_sound {f : Vertex → Vertex → Bool} (h : allPairs f = true)
    (i j : Vertex) : f i j = true := allV_sound (allV_sound h i) j

def upper (q i j : Nat) : Bool := q.testBit (i + j*(j-1)/2)
def edge (g : Nat) (i j : Vertex) : Bool :=
  if Nat.blt i.val j.val then upper g i.val j.val else
    Nat.blt j.val i.val && upper g j.val i.val
def digit (w : Nat) (i : Vertex) : Nat := Nat.land 31 (Nat.shiftRight w (5 * i.val))

def applyCode (w : Nat) (i : Vertex) : Vertex := vertex (digit w i)

structure Code where
  fwd : Nat
  rev : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def Code.fn (p : Code) := applyCode p.fwd

def Code.valid (p : Code) : Bool :=
  allV fun i =>
    (Nat.blt (digit p.fwd i) 20 && Nat.blt (digit p.rev i) 20) &&
    ((applyCode p.rev (p.fn i) == i) && (p.fn (applyCode p.rev i) == i))

def Code.perm (p : Code) (h : p.valid = true) : Vertex ≃ Vertex where
  toFun := p.fn
  invFun := applyCode p.rev
  left_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).1
  right_inv i := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allV_sound h i)).2).2
theorem edge_sym (q : Graph) (a b : Vertex) : edge q a b = edge q b a := by
  rcases lt_trichotomy a.val b.val with h|h|h
  · simp [edge,Nat.blt_eq,h,not_lt_of_ge h.le]
  · rw [Fin.ext h]
  · simp [edge,Nat.blt_eq,h,not_lt_of_ge h.le]
structure Reply where
  s : Nat
  r : Nat
  idx : Nat
  perm : Code

structure Ring where
  d : Nat
  order : Code
  replies : List Reply

structure Row where
  g : Graph
  rings : List Ring
def pos (R : Ring) (i : Vertex) := (applyCode R.order.rev i).val

def cycles (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  R.order.valid && Nat.ble 4 R.d && Nat.blt R.d n &&
  allV (fun j => (edge q i (R.order.fn j) == Nat.blt j.val R.d)) &&
  allBelow (fun j => edge q (R.order.fn (vertex j))
    (R.order.fn (vertex ((j+1)%R.d)))) R.d

def legal (R : Ring) (s r : Nat) : Bool :=
  Nat.ble (s+2) r && !((s == 0) && (r+1 == R.d))

def newEdge (q : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat)
    (a b : Vertex) : Bool :=
  let near := fun z => (z == i) || (Nat.ble s (pos R z) && Nat.ble (pos R z) r)
  let move := fun z => Nat.blt s (pos R z) && Nat.blt (pos R z) r
  if a.val == n then near b
  else if b.val == n then near a
  else edge q a b && !(((a == i) && move b) || ((b == i) && move a))


/-- The early levels precede degree-histogram pruning. -/
def eligible (_n : ℕ) (_G : AdjTable) := true
def response (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  (s == a.s) && (r == a.r) && a.perm.valid &&
    (match targets[a.idx]? with
    | none => false
    | some t => allPairs (fun u v => newEdge q n i R s r u v ==
         edge t (a.perm.fn u) (a.perm.fn v)))

def allSplits (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || !eligible n (newEdge q n i R s r) ||
      R.replies.any (response targets q n i R s r)) r) R.d

def checkRow (targets : List Graph) (n : Nat) (r : Row) : Bool :=
  allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => allSplits targets r.g n (vertex i) R) n

def level (n : Nat) (src : List Row) (dst : List Graph) :=
  allList (checkRow dst n) src

theorem allSplits_sound {targets : List Graph} {q : Graph} {n : Nat} {i : Vertex}
    {R : Ring} (h : allSplits targets q n i R = true) {s r : ℕ}
    (hs : s+2 ≤ r) (hr : r < R.d) (hne : ¬ (s = 0 ∧ r+1 = R.d))
    (hc : eligible n (newEdge q n i R s r) = true) :
    ∃ t ∈ targets, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i R s r u v = edge t (p u) (p v) := by
  have x := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 r hr
  have y := (allBelow_iff _ _).mp x s (by omega)
  have e : legal R s r = true := by simp [legal,Nat.ble_eq,hs]; omega
  simp only [hc,e,Bool.not_true,Bool.false_or,List.any_eq_true] at y
  obtain ⟨a,_,ha⟩ := y
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha
  have hp := (Bool.and_eq_true_iff.mp h₁).2
  split at h₂
  · contradiction
  · rename_i t he
    exact ⟨t,List.mem_of_getElem? he,a.perm.perm hp,fun u v => eq_of_beq (allPairs_sound h₂ u v)⟩

variable {q : Graph} {n d : ℕ} {i u v : Vertex} {p : Equiv.Perm Vertex} {C : Vertex → Bool} {R : Ring} {H : AdjTable}
theorem convert_in_order (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Same (newEdge q n i R s r) H := by
  obtain ⟨le,ltd,non,bit,hb⟩ := choice_in_order (edge_sym q) link cut lt
  let s := (p.symm u).val
  let r := (p.symm v).val
  have sr : s < r := lt
  have ord (j : Vertex) : edge q i j = true ↔ pos R j < d := by
    rw [inv]; simpa using link.nbr (p.symm j)
  have js (j) : pos R j = s ↔ j = u := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have jr (j) : pos R j = r ↔ j = v := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have inside (j : Vertex) : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
      innerArc (edge q) i u v C bit j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.blt_eq,innerArc,bne_iff_ne]
    have e (a : edge q i j = true) (ju : j ≠ u) (jv : j ≠ v) :
        s < pos R j ∧ pos R j < r ↔ (C j == bit) = true := by
      rw [← hb j ⟨a,ju,jv⟩,inv]
      simp [s,r,between,Nat.blt_eq]
    constructor
    · intro m
      have a := (ord j).mpr (m.2.trans ltd)
      have ju := mt (js j).mpr m.1.ne'
      have jv := mt (jr j).mpr m.2.ne
      exact ⟨⟨⟨a,ju⟩,jv⟩,(e a ju jv).mp m⟩
    · rintro ⟨⟨⟨a,ju⟩,jv⟩,he⟩
      exact (e a ju jv).mpr he

  have near (j : Vertex) : ((j == i) || (Nat.ble s (pos R j) && Nat.ble (pos R j) r)) =
      ((j == i) || (j == u) || (j == v) || innerArc (edge q) i u v C bit j) := by
    rw [← inside]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,
      ← js j,← jr j]
    by_cases e : j = i <;> simp [e]; omega
  refine ⟨s,r,le,ltd,non,?_⟩
  have eq : newEdge q n i R s r = detached (edge q) n i u v C bit := by
    funext a b
    simp only [newEdge,detached,near,inside]
  rw [eq]
  exact graphs bit

theorem convert_cut (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Same (newEdge q n i R s r) H := by
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact convert_in_order link inv cut f graphs
  · exact convert_in_order link inv (cut.swap (edge_sym q)) f
      (fun c => by rw [detached_swap]; exact graphs c)

variable {src : List Row} {dst : List Graph}
theorem split_sound (hn : n < 20) (e : level n src dst = true)
    (hq : q ∈ src.map Row.g) (hs : SplitOf (edge q) n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ g ∈ dst, Same (edge g) H := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,u,v,C,hi,c,graphs⟩ := hs
  have h := (allList_iff _ _).mp e a ha
  have t := (allBelow_iff _ _).mp h i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at t
  split at t
  · contradiction
  · rename_i R hr
    have hc := (Bool.and_eq_true_iff.mp t).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
    let p := R.order.perm hp
    have hl : Link (edge a.g) i R.d p := by
      refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
      change edge _ _ (R.order.fn j) = true ↔ _
      rw [eq_of_beq (allV_sound adj j),Nat.blt_eq]
    obtain ⟨s,r,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) hl (fun _ => rfl) c graphs
    obtain ⟨g,hg,f,hf⟩ := allSplits_sound t h₁ h₂ h₃ (fit _ h₄)
    obtain ⟨j,hj⟩ := h₄
    refine ⟨g,hg,f.symm.trans j,fun x y => ?_⟩
    simpa [Equiv.trans_apply] using
      (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

end T20.Hull20.Census
