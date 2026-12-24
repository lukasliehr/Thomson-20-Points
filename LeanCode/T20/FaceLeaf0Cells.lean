import T20.FaceLeaf0Lines
import T20.FaceLeaf0ProjectionData
import T20.PairUnit

namespace T20.FaceLeaf0
open FacePilot (signed)
noncomputable section
abbrev Slab := Fin 50
def n (fine : Bool) := if fine then 16 else 8
def ns (fine : Bool) (x : Nat) : Slab := Fin.ofNat 50 ((if fine then 9 else 0)+x)
def es (fine : Bool) (x : Nat) : Slab := Fin.ofNat 50 ((if fine then 34 else 26)+x)
def lane (bits width i : Nat) (b : ℤ) := (FacePilot.slot bits width i:ℤ)-b
def freeze8 {α} (f : Fin 8 → Int) (k : (Fin 8 → Int) → α) : α :=
  Pair.forceInt (f 0) fun a => Pair.forceInt (f 1) fun b =>
  Pair.forceInt (f 2) fun c => Pair.forceInt (f 3) fun d =>
  Pair.forceInt (f 4) fun e => Pair.forceInt (f 5) fun h =>
  Pair.forceInt (f 6) fun u => Pair.forceInt (f 7) fun v => k ![a,b,c,d,e,h,u,v]

theorem freeze8_eq {α} (f : Fin 8 → Int) (k : (Fin 8 → Int) → α) : freeze8 f k = k f := by
  simp only [freeze8,Pair.forceInt_eq]; congr 1; funext i; fin_cases i <;> rfl

def rowTest (limit : Int) (d x y z a0 a1 e r0 r1 s : Nat) (book : Nat) (fine : Bool) : Bool :=
  let t := y*d+z
  let sup := lane s 32 t (2^31)
  if sup < 0 then true else
  let offset := if fine then 8 else 0
  let ln (a pos : Nat) (bit : Bool) := signed book 64 ((24*a+offset+pos)*2+bit.toNat)
  let idx (i : Fin 8) := (y+(i.val.testBit 1).toNat)*(d+1)+z+(i.val.testBit 2).toNat
  let g (i : Fin 8) := ln 0 x (i.val.testBit 0)+ln 1 y (i.val.testBit 1)+ln 2 z (i.val.testBit 2)+
    (lane (if i.val.testBit 0 then a1 else a0) 80 (idx i) (2^70)-lane e 80 t (2^70))/16384
  let r (i : Fin 8) := lane (if i.val.testBit 0 then r1 else r0) 32 (idx i) (2^31)+sup
  freeze8 g fun G => freeze8 r fun R => FaceDual.check limit R G

def cellOK (f : Facet) (fine : Bool) (x y z : Nat) :=
  rowTest (faceMin f) (n fine) x y z (ProjectionData.output f (ns fine x)) (ProjectionData.output f (ns fine (x+1)))
    (ProjectionData.output f (es fine x)) (ProjectionData.support (ns fine x))
    (ProjectionData.support (ns fine (x+1))) (ProjectionData.support (es fine x)) (Lines.lines f) fine

def blockOK (f : Facet) (x y z : Fin 8) :=
  cellOK f false x y z || decide (∀ a b c : Bool, cellOK f true (x.val*2+a.toNat) (y.val*2+b.toNat) (z.val*2+c.toNat) = true)

def covers (f : Facet) := ∀ x y z : Fin 8, blockOK f x y z = true
end
end T20.FaceLeaf0
