import T20.FaceTileRun
import T20.FaceQueuePrices
import T20.FaceEdgeData
namespace T20.FaceTile
open FaceQueue Routing
noncomputable section
structure Seed where
  mask : Nat
  graph : Nat
  grid : Nat
  root : Nat
  topology : Nat
  angles : Fin 36 → Nat
  factors : Fin 36 → Nat
  lines : Fin 36 → Nat

def seedDegree (p : Seed) := bytes p.root 1 1
def seedCode (p : Seed) := bytes p.root 0 1
def weight (p : Seed) (i : Nat) : Int :=
  let d := seedDegree p
  let w := d+2
  let q : Nat := if i<500 then 21 else if i<520 then 26 else if i<736 then 28 else 26
  if (if seedCode p<4 then 736 else 952) ≤ i then 0 else
     ((FacePilot.slot (p.root >>> 16) w i:Int)-(2:Int)^(w-1)) * (2:Int)^(q-d)
def third (p : Seed) (f a : Nat) := bytes p.topology (9*f+a) 1
def edgeId (p : Seed) (f a : Nat) := bytes p.topology (9*f+3+a) 1
def sign (p : Seed) (f a : Nat) := bytes p.topology (9*f+6+a) 1
def adj (p : Seed) (i j : Nat) := (Pair.adj p.mask i).testBit j
def triangleList (p : Seed) := (List.range 20).flatMap fun i => (List.range i).flatMap fun j =>
  ((List.range j).filter fun k => adj p i j && adj p j k && adj p k i).map fun k => (i,j,k)
def rankList (p : Seed) := (List.range 190).filter fun h => adj p (Pair.firstLabel h) (Pair.secondLabel h)
def pairId (p : Seed) (f a : Nat) :=
  let i := third p f ((a+1)%3); let j := third p f ((a+2)%3)
  Pair.rankOf (min i j) (max i j)
def incidence (p : Seed) := (triangleList p).length = 36 ∧ (rankList p).length = 54 ∧
  ∀ (f : Fin 36), (triangleList p)[f.val]? = some (third p f 0,third p f 1,third p f 2) ∧
    ∀ a : Axis, (rankList p)[edgeId p f a]?=some (pairId p f a) ∧
    sign p f a=((List.range (3*f.val+a.val)).filter (fun i => edgeId p (i/3) (i%3)=edgeId p f a)).length ∧
    sign p f a<2
def coefficients (p : Seed) (f : Fin 36) (a : Axis) (k : Nat) := unsignedLine (p.factors f) (11*a.val+k)
def originals (p : Seed) (f : Fin 36) (a : Axis) (k : Nat) : Int :=
  if k=0 then 2^28 else if k<7 then
    let st := FacePilot.ranks.getD (k-1) 0
    let n := FacePilot.ranks.getD k 0-st
    let pair := pairId p f a
    FaceQueue.Prices.grad (p.root >>> 16) (seedDegree p) (Pair.firstLabel pair) (Pair.secondLabel pair) n st
  else (if sign p f a=0 then -1 else 1)*weight p (520+4*edgeId p f a+k-7)
def matchesFactors (p : Seed) (f : Fin 36) := (∀ a : Axis, unsignedLine (p.angles f) a.val = weight p (500+third p f a) ∧
    (∀ k : Fin 11, coefficients p f a k = originals p f a k) ∧ FacePilot.total (fun k => |coefficients p f a k|) 11 ≤ 12*(2:ℤ)^28) ∧
    ∀ k : Angle, let w := unsignedLine (p.angles f) (3+k.val)
                 0 ≤ w ∧ w ≤ 2^26 ∧ w = weight p (736+4*edgeId p f (k.val/4)+k.val%4)

def allKnots (p : Seed) := 2*p.grid-8
def stored (p : Seed) (f : Fin 36) (a : Axis) (k : Nat) (hi : Bool) :=
  unsignedLine (p.lines f) (2*(a.val*allKnots p+k)+hi.toNat)
def adjusted (p : Seed) (f : Fin 36) (a : Axis) (k j : Nat) :=
  let coeff := coefficients p f a
  let fee := 6*(2:Int)^26-FacePilot.total (fun i => min 0 (coeff i)) 11
  FacePilot.total (fun i => unsignedLine (FaceEdge.raw (Fin.ofNat 120 k)) (11*j+i)*coeff i) 11-fee
def validLines (p : Seed) (f : Fin 36) := ∀ (a : Axis) (k : Fin (allKnots p)) (j : Fin 7),
  (((6-j.val:Nat):Int)*stored p f a k false+(j.val:Int)*stored p f a k true)*262144 ≤ 6*adjusted p f a k j
end
end T20.FaceTile
