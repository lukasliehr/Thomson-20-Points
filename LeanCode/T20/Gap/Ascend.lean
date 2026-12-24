import Lean.Elab.Term
namespace T20.Gap.Ascend
open Lean Elab Term

private partial def repeatLane (a w n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then a else
    let half := repeatLane a w (n/2)
    let pair := half ||| (half <<< (w*(n/2)))
    if n%2=0 then pair else a ||| (pair <<< w)

private def ascend (n w a x : Nat) : Nat := Id.run do
  let m := n+1
  let s := w*m^a
  let mask := repeatLane ((1 <<< s)-1) (s*m) (m^(2-a))
  let mut y := 0
  for j in [0:m] do
    y := y + (y <<< s) + (x &&& (mask <<< (j*s)))
  return y

/-- Produce a single ordinary numeral without a second copy of the intermediate file.
Each emitted numeral is compared with the Lean4CAP operation in the kernel. -/
elab "ascWord% " src:ident degree:num width:num axis:num : term => do
  let name ← resolveGlobalConstNoOverload src
  let info ← getConstInfo name
  let some expr := info.value? | throwError "missing input definition"
  let .lit (.natVal start) := expr.consumeMData | throwError "expected an input numeral"
  if axis.getNat ≥ 3 then throwError "invalid ascension axis"
  return mkRawNatLit (ascend degree.getNat width.getNat axis.getNat start)
end T20.Gap.Ascend
