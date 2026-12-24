import Lean.Elab.Term

/-! Sparse files contain nonzero monomials only. The elaborator produces a
plain natural literal. The identity and sign tests still check the full word. -/
namespace T20.Gap.Payload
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

private partial def repeated (word width n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then word else
    let half := repeated word width (n/2)
    let pair := half ||| (half <<< (width*(n/2)))
    if n%2=0 then pair else word ||| (pair <<< width)

private partial def decode (b : ByteArray) (size width height start count cursor : Nat) :
    Nat × Nat :=
  let pos := cursor * (4+size)
  let biased := 1 <<< (height-1)
  let slot := if pos < b.size then little b pos 4 else start+count
  if slot ≥ start+count then (repeated biased width count,cursor)
  else if count ≤ 1 then (little b (pos+4) size,cursor+1)
  else
    let left := count / 2
    let (a,c) := decode b size width height start left cursor
    let (d,e) := decode b size width height (start+left) (count-left) c
    (a ||| (d <<< (left*width)),e)

elab "gapWord% " path:str slots:num bits:num height:num : term => do
  let b ← IO.FS.readBinFile path.getString
  let w := bits.getNat
  let h := height.getNat
  let n := slots.getNat
  if h < 1 || h > w || n < 1 then throwError "invalid packed dimensions"
  let size := (h+7)/8
  if b.size % (size+4) != 0 then throwError "truncated packed coefficient"
  let mut prev := 0
  for i in [0:b.size/(size+4)] do
    let j := little b (i*(4+size)) 4
    if j < prev || j ≥ n then throwError "unordered or out-of-range coefficient"
    prev := j+1
  let (result,read) := decode b size w h 0 n 0
  if (size+4)*read != b.size then throwError "unread coefficients"
  return mkRawNatLit result
end T20.Gap.Payload
