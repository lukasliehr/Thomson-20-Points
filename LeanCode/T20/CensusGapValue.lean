import T20.CensusGapProfile
import T20.CensusPatternCheck
namespace T20.PackedCensus.Profile
open T20.Hull20 T20.CensusAssociation CAP
noncomputable section
def price (d : Nat) := if Nat.beq d 0 then 0 else 1 <<< (5*(d-4))
theorem price_eq (d : Nat) : price d = unitOrZero d := by simp [price,unitOrZero,Nat.beq_eq,Census.degUnit,Nat.one_shiftLeft]
def rawValue (h d x y m : Nat) := h+(price (d+1-m)+price (m+3)+price (x+1)+price (y+1))-(price d+price x+price y)
theorem raw_eq (h d x y m : Nat) : rawValue h d x y m=Abstract.childHist h d x y m := by
  simp only [rawValue,Abstract.childHist,price_eq]

def pricedReject (n h d x y m w : Nat) :=
  (Nat.blt x 20 && Nat.blt y 20 && Nat.blt m 20 && w.testBit (address x y m)) ||
    !Census.histAllowed (n+1) (rawValue h d x y m)
theorem priced_eq {n h d w : Nat} (safe : SafeWord n h d w) (x y m : Nat) :
    pricedReject n h d x y m w = !Census.histAllowed (n+1) (Abstract.childHist h d x y m) := by
  rw [pricedReject,raw_eq]
  cases t : (Nat.blt x 20 && Nat.blt y 20 && Nat.blt m 20 && w.testBit (address x y m))
  · simp
  · simp only [Bool.and_eq_true,Nat.blt_eq] at t
    rw [safe x y m t.1.1.1 t.1.1.2 t.1.2 t.2]; rfl

def applyFour {α : Type} (a b c d : Nat) (f : Nat → Nat → Nat → Nat → α) :=
  frcN a fun x => frcN b fun y => frcN c fun z => frcN d (f x y z)
theorem four_eq {α : Type} (a b c d : Nat) (f : Nat → Nat → Nat → Nat → α) :
    applyFour a b c d f = f a b c d := rfl
def missing (n base old i : Nat) (D : RingData) (s r w : Nat) :=
  applyFour (CAP.slot 5 old i) (CAP.slot 5 old (dig D.forward s)) (CAP.slot 5 old (dig D.forward r)) (r-s-1)
    (fun d x y m => pricedReject n base d x y m w)

theorem degree_arg {g q j : Nat} {k : Vertex} (eq : laneGraph 24 g=Census.edge q) (ix : j=k.val) :
    CAP.slot 5 (degrees g 20) j = Census.degree (Census.edge q) k :=
  (congrArg (CAP.slot 5 (degrees g 20)) ix).trans ((degreeAt g k).trans (congrArg (fun G => Census.degree G k) eq))

theorem missing_degrees {g q n w : Nat} (eq : laneGraph 24 g=Census.edge q) (i : Vertex) {D : RingData}
    (safe : SafeWord n (graphHist g) (CAP.slot 5 (degrees g 20) i.val) w)
    (hp : D.ring.order.valid=true) {s r : Nat} (hs : s<20) (hr : r<20) :
    let p := D.ring.order.perm hp
    missing n (graphHist g) (degrees g 20) i.val D s r w =
      !Census.histAllowed (n+1) (Abstract.childHist (Census.histogram (Census.edge q)) (Census.degree (Census.edge q) i)
         (Census.degree (Census.edge q) (p (vertex s))) (Census.degree (Census.edge q) (p (vertex r))) (r-s-1)) := by
  intro p
  have fs : (p (vertex s)).val=dig D.forward s := Abstract.forward_index hp hs
  have fr : (p (vertex r)).val=dig D.forward r := Abstract.forward_index hp hr
  rw [missing,four_eq,priced_eq safe]
  rw [degree_arg (k:=i) eq rfl,degree_arg eq fs.symm,degree_arg eq fr.symm,graphHist_eq,eq]
end
end T20.PackedCensus.Profile
