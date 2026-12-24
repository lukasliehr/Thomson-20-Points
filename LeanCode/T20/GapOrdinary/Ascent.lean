import T20.Gap.Baseline

/-! Stage each one-axis ascent at an independently checked numeral.
The bias intermediates are closed formulas and need no coefficient files. -/
noncomputable section
namespace T20.GapOrdinary.Ascent
open CAP CAP.Bernstein
open T20.Gap.Unit (baseline bin bias)

def first (P : Params) (v : ℕ) := asc P.n (vs1 P) (msk1 P) v
def second (P : Params) (v : ℕ) := asc P.n (vs2 P) (msk2 P) v
def third (P : Params) (v : ℕ) := asc P.n (vs3 P) (msk3 P) v

def bias1 (P : Params) :=
  Nat.shiftLeft (Nat.mul (bin P.n (vs1 P))
    (ones (vs2 P) (Nat.mul (P.n+1) (P.n+1)))) (Nat.sub P.aH 1)

def bias2 (P : Params) :=
  Nat.shiftLeft (Nat.mul (Nat.mul (bin P.n (vs1 P)) (bin P.n (vs2 P)))
    (ones (vs3 P) (P.n+1))) (Nat.sub P.aH 1)

theorem finish {P : Params} {v x y z : ℕ} (a : first P v = x)
    (b : second P x = y) (c : third P y = z) : asc3 P v = z :=
  (congrArg (fun q => third P (second P q)) a).trans
    ((congrArg (third P) b).trans c)

theorem negative {P : Params} (a : first P (bias P) = bias1 P)
    (b : second P (bias1 P) = bias2 P)
    (c : third P (bias2 P) = baseline P) : asc3 P (bias P) = baseline P :=
  finish a b c

#print axioms negative
end T20.GapOrdinary.Ascent
