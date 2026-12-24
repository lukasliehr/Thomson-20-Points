import Lean.Elab.Term

/-! Generate an intermediate natural numeral for a dyadic child.
A separate kernel equality is required at each use of a generated numeral. -/
namespace T20.Gap.Branch
open Lean Elab Term

private partial def repeatLane (a w n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then a else
    let half := repeatLane a w (n/2)
    let pair := half ||| (half <<< (w*(n/2)))
    if n%2=0 then pair else a ||| (pair <<< w)

private def transform (n w a side b : Nat) : Nat := Id.run do
  let m := n+1
  let width := w * m^a
  let mask := repeatLane ((1 <<< width)-1) (width*m) (m^(2-a))
  let low := repeatLane ((1 <<< n)-1) w (m*m*m)
  let x := (b - (b &&& low)) >>> n
  let mut acc := 0
  for j in [0:m] do
    let k := if side = 0 then n-j else j
    acc := acc + (acc <<< (width+1)) + ((x >>> (width*k)) &&& mask)
  return acc

elab "branchWord% " src:ident degree:num width:num path:str : term => do
  let name ← resolveGlobalConstNoOverload src
  let info ← getConstInfo name
  let some expr := info.value? | throwError "missing input definition"
  let .lit (.natVal start) := expr.consumeMData | throwError "expected an input numeral"
  let mut b := start
  for ch in path.getString.toList do
    let i := ch.toNat - '0'.toNat
    if i ≥ 6 then throwError "invalid child"
    b := transform degree.getNat width.getNat (i/2) (i%2) b
  return mkRawNatLit b
end T20.Gap.Branch
