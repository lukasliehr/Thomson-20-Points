import Lean.Elab.Term
namespace T20.PackedCensus.Input
open Lean Elab Term

private initialize cache : IO.Ref (String × ByteArray) ← IO.mkRef ("",ByteArray.empty)

private partial def little (b : ByteArray) (start size : Nat) : Nat :=
  if size ≤ 7 then Id.run do
    let mut n : UInt64 := 0
    for i in [0:size] do
      n := n ||| ((b[start+i]!).toUInt64 <<< (8*i).toUInt64)
    return n.toNat
  else
    let half := size / 2
    little b start half ||| (little b (start + half) (size - half) <<< (8*half))

/-- Each elaboration embeds a concrete natural-number literal. The last input file
is cached within one Lean process to serve multiple slices of the same archive. -/
elab "censusSlice% " p:str a:num l:num : term => do
  let path := p.getString
  let (prev,buf) ← cache.get
  let bytes ← if prev == path then pure buf else do
    let data ← IO.FS.readBinFile path
    cache.set (path,data)
    pure data
  let start := a.getNat
  let size := l.getNat
  unless start+size ≤ bytes.size do throwError "census slice exceeds input"
  return mkRawNatLit (little bytes start size)
end T20.PackedCensus.Input
