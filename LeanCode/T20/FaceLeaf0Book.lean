import T20.FaceLeaf0Data
import T20.FacePilot
import T20.PairRuns
import T20.RoutingLookup00
import Mathlib.Analysis.Real.Pi.Bounds

namespace T20.FaceLeaf0
noncomputable section
open FacePilot (signed total weight)
set_option maxRecDepth 80000
set_option maxHeartbeats 0
def mask := Routing.bytes Routing.block000.masks 0 80
def pair (h : Nat) := (Routing.bytes Data.pairs (2*h) 1, Routing.bytes Data.pairs (2*h+1) 1)
def classId (h : Nat) := Routing.bytes Data.slots h 1
def vertex (f a : Nat) := Routing.bytes Data.tri (3*f+a) 1
def edgeId (f a : Nat) := Routing.bytes Data.faceEdges (3*f+a) 1
def side (f a : Nat) := Routing.bytes Data.faceSides (3*f+a) 1
def X (i : Nat) := signed Data.matrix 32 i
def coeff (h k : Nat) := signed Data.gram 64 (7*h+k)
def fee (h : Nat) := signed Data.fees 64 h
def faceMin (f : Nat) := signed Data.minima 64 f
def diagLoss (h : Nat) := 12*(2:ℤ)^26 - total (fun k => min 0 (coeff h k)) 7

theorem route : Routing.block000.first = FacePilot.Data.censusIndex ∧
    Routing.pos Routing.addressed000.faceOffsets 0 = 0 ∧ Routing.pos Routing.addressed000.faceOffsets 1 = 1554 ∧
    Routing.bytes Routing.block000.routes 0 1 = 1 ∧
    Routing.graph6 (FacePilot.Data.key + (10 <<< 264)) = some (Routing.graphKey mask) ∧
    Routing.bytes Routing.block000.faceData 0 4 = 1550 ∧ Routing.bytes Routing.block000.faceData 4 1 = 0 ∧
    Routing.bytes Routing.block000.faceData 5 1549 = FacePilot.Data.rawLeaf ∧
    FacePilot.Data.lo = 0 ∧ FacePilot.Data.hi = Routing.top := by decide +kernel

theorem decode : ∀ i : Fin 952, X i = weight i := by decide +kernel

theorem classes : ∀ h : Fin 190, pair h = (Pair.firstLabel h, Pair.secondLabel h) ∧
    classId h = Pair.slot mask (pair h).1 (pair h).2 ∧ classId h < 12 ∧
    (classId h = 0 ↔ FacePilot.edge (pair h).1 (pair h).2 = true) := by decide +kernel

theorem incidence : ∀ f : Fin 36, FacePilot.faces[f.val]? = some (vertex f 0, vertex f 1, vertex f 2) ∧
    ∀ a : Fin 3, let i := vertex f ((a.val+1)%3); let j := vertex f ((a.val+2)%3)
    FacePilot.edges[edgeId f a]? = some (min i j,max i j) ∧
    side f a = ((List.range (3*f.val+a.val)).filter (fun t => edgeId (t/3) (t%3)=edgeId f a)).length ∧
    side f a < 2 := by decide +kernel

theorem two_sides : ∀ e : Fin 54, ∀ s : Fin 2,
    ((List.range 108).filter fun t => edgeId (t/3) (t%3)=e.val ∧ side (t/3) (t%3)=s.val).length = 1 := by decide +kernel

def gram (h k : Nat) : Int :=
  if k=0 then 2^28 else
    let st := FacePilot.ranks.getD (k-1) 0
    let n := FacePilot.ranks.getD k 0-st
    total (fun t => X ((st+t)*20+(pair h).1)*X ((st+t)*20+(pair h).2)) n / 16384

theorem grams : ∀ h : Fin 190, (∀ k : Fin 7, coeff h k = gram h k) ∧
    total (fun k => |coeff h k|) 7 ≤ 12*(2:ℤ)^28 := by decide +kernel

def angleCost (w : Int) := (w*(if 0 ≤ w then 6746518853 else 6746518852)+1048575)/1048576

theorem corrections : Data.trace = -(total (fun i => X i * X i) 500) / 64 ∧
    Data.angle = -(total (fun i => angleCost (X (500+i))) 20) ∧
    (∀ i : Fin 500, |X i| ≤ 2^21) ∧ (∀ i : Fin 20, |X (500+i)| ≤ 2^26) := by decide +kernel

theorem sum_and_ceiling :
    Data.trace + Data.angle + total fee 190 + total faceMin 36 = Data.total ∧
    Data.total * 10^9 > 150881568334*(2:ℤ)^36 := by decide +kernel
#print axioms route
#print axioms sum_and_ceiling
end
end T20.FaceLeaf0
