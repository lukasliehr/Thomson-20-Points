import T20.OctaSideOrder
import T20.OctaShapeClasses
import T20.OctaFeatures
namespace T20.Octa.Shapes
open TerminalDomain FactorDot Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

abbrev P := Fin 20 × Fin 20
def axis (t : Fin 1140) (n : Nat) : Nat :=
  let r := (role t).2.2.2.2
  if n=0 then r.1 else if n=1 then r.2.1 else r.2.2
def invAxis (t : Fin 1140) (n : Nat) : Nat := if n=axis t 0 then 0 else if n=axis t 1 then 1 else 2
def e (t : Fin 1140) (n : Nat) : P := axisPair t (axis t n)
def common (a b : P) : Fin 20 := if a.1=b.1 ∨ a.1=b.2 then a.1 else a.2
def v (t : Fin 1140) (n : Nat) : Fin 20 :=
  if n=0 then common (e t 0) (e t 1) else if n=1 then common (e t 0) (e t 2) else common (e t 1) (e t 2)
def tab3 {α} (f : Nat → α) := [f 0,f 1,f 2]
def makePart (t : Fin 1140) (n : Nat) : ℚ × ℚ × Nat :=
  let p := e t n
  let d := data p.1 p.2
  let idx := ShareData.ids[20*pairIndex p.1 p.2+(v t (2-n)).val]!
  (d.lo,d.hi,idx)

abbrev GramRun := Nat × Nat
def extractRow (i : Fin 20) (k : Fin 6) (a b : Fin 20) (h : Nat) : GramRun :=
  let start := EndpointRoot.starts[(6*i.val+k.val)*20+b.val]!
  let G := (RootGram.matrices (RootExpansion.blockId i k))[EndpointRoot.rowPos i k a h]!.dots
  let z := if k=0 then CAP.slot 80 G 0 else 0
  let omitted := if k=0 then 1 else 0
  (z,Routing.bytes G (10*start) (10*(EndpointRoot.arity i k b-omitted)))

def beta (t : Fin 1140) (a : Nat) (k : Fin 6) : List GramRun :=
  let i := v t a
  let j := v t (if a=0 then 1 else 0)
  let l := v t (if a=2 then 1 else 2)
  (List.range (EndpointRoot.arity i k j)).map (extractRow i k j l)

abbrev Side := Nat × Nat × Nat × Nat
def side (t : Fin 1140) (z : Nat × Nat) : Side :=
  let r := (FactorData.edgeForms[z.1]!).2.2.2.2
  (invAxis t z.2,r.1,r.2.1,r.2.2)
def leSide (a b : Side) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else if a.2.1 != b.2.1 then a.2.1 < b.2.1 else
  if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1 else a.2.2.2 ≤ b.2.2.2
structure Shape where
  residual : Nat
  bank : Nat
  axes : List Nat
  pairs : List (ℚ × ℚ × Nat)
  kernels : List (List (List GramRun))
  sides : List Side
  deriving DecidableEq, Inhabited

def shape (t : Fin 1140) : Shape :=
  ⟨rowId t,(sourceRole t).1,tab3 (fun a => invAxis t (sourceAxis t a)),tab3 (makePart t),
   tab3 (fun a => (List.range 6).map fun k => beta t a (Fin.ofNat 6 k)),
   (sortedAttachments[t.val]!.map (side t))⟩

def classId (t : Fin 1140) : Nat := classes[t.val]!
def anchor (k : Nat) : Fin 1140 := Fin.ofNat 1140 representatives[k]!
def anchorOf (t : Fin 1140) := anchor (classId t)

end
end T20.Octa.Shapes
