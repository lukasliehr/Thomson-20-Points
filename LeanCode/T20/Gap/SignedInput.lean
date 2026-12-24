import Lean.Elab.Term

/-! Read the nonzero coefficients in order and produce one signed literal.
The subsequent kernel identity checks each proposed value at the Kronecker point. -/
namespace T20.Gap.Proposal
open Lean Elab Term

private partial def little (b : ByteArray) (start size : Nat) : Nat :=
  if size ≤ 7 then Id.run do
    let mut n : UInt64 := 0
    for i in [0:size] do
      n := n ||| ((b[start+i]!).toUInt64 <<< (8*i).toUInt64)
    return n.toNat
  else
    let half := size / 2
    little b start half ||| (little b (start+half) (size-half) <<< (8*half))

private partial def total (b : ByteArray) (len width start count : Nat) : Nat × Int :=
  if count ≤ 1 then
    let p := start*(5+len)
    let n : Int := little b (p+5) len
    (little b p 4, if b[p+4]! = 0 then n else -n)
  else
    let m := count/2
    let left := total b len width start m
    let right := total b len width (start+m) (count-m)
    (left.1,left.2 + (right.2 <<< (width*(right.1-left.1))))

elab "gapSigned% " path:str width:num bytes:num slots:num : term => do
  let b ← IO.FS.readBinFile path.getString
  let w := width.getNat
  let l := bytes.getNat
  let m := slots.getNat
  if l=0 || l*8 > w || w=0 || m=0 then throwError "invalid proposal dimensions"
  if b.size % (l+5) != 0 then throwError "truncated proposal"
  let n := b.size/(l+5)
  if n=0 then return mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0)
  let mut prev := 0
  for i in [0:n] do
    let k := little b (i*(l+5)) 4
    if k<prev || k≥m then throwError "invalid monomial order"
    prev := k+1
  let (off,z) := total b l w 0 n
  let val := z <<< (w*off)
  if val < 0 then return mkApp (mkConst ``Int.negSucc) (mkRawNatLit (val.natAbs-1))
  return mkApp (mkConst ``Int.ofNat) (mkRawNatLit val.natAbs)
end T20.Gap.Proposal
