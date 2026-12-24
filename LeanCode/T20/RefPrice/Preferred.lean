import T20.RefPrice.Throughput
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)

open T20.Separation.Poly

def flex (n w : ℕ) (e : Expr) :=
  if (Direct.total e).blt n.succ then Direct.single n w e else Direct.zero n w e

theorem flex_ok {n w : ℕ} {e : Expr} (h : flex n w e = true) :
    signedCheck (cube n w) 0 0 e = true := by
  unfold flex at h
  split at h
  · exact Direct.one h
  · rwa [←Direct.same]

def attempt (W : Certificate) (D : Matrices) (B : Bank) (E : T → R)
    (s : T) (b : Packet) (n bits : ℕ) :=
  aligned s (W.line s) && allowed s b.blocks && flex n bits (residual W D B E s b).num

theorem fastProof {W D B E s b n bits} (h : attempt W D B E s b n bits=true) :
    quick W D B E s b n bits=true := by
  have a := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨a.1,flex_ok a.2⟩

def pairAttempt (B : Bank) (D : Matrices) (W : Certificate) (q : Task) (p : PairId) (n width : ℕ) :=
  flex n width (shortEquation B D W q p).num
theorem fastPair {B D W q p n width} (h : pairAttempt B D W q p n width=true) :
    shortTest B D W q p n width=true := flex_ok h

#print axioms fastProof
#print axioms fastPair
end
end T20.ReferenceStage.Price
