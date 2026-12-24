import Lean.Elab.Term
import Init.Omega

namespace T20.CensusFastInput
open Lean Elab Term
private initialize cache : IO.Ref (String × ByteArray) ← IO.mkRef ("",ByteArray.empty)

/-- Read an aligned block after the range check has been established by the caller. -/
private def chunk (b : ByteArray) (p : Nat) (h : p+8≤b.size) : UInt64 :=
  b[p].toUInt64 ||| (b[p+1].toUInt64 <<< 8) ||| (b[p+2].toUInt64 <<< 16) ||| (b[p+3].toUInt64 <<< 24) |||
  (b[p+4].toUInt64 <<< 32) ||| (b[p+5].toUInt64 <<< 40) ||| (b[p+6].toUInt64 <<< 48) ||| (b[p+7].toUInt64 <<< 56)

private partial def words (b : ByteArray) (p n : Nat) (h : p+8*n≤b.size) : Nat :=
  if hz : n=0 then 0 else if ho : n=1 then (chunk b p (by omega)).toNat else
  let k := n/2
  words b p k (by omega) ||| (words b (p+8*k) (n-k) (by omega) <<< (64*k))

private def tail (b : ByteArray) (p : Nat) (n : Nat) (h : p+n≤b.size) : Nat :=
  match n with
  | 0 => 0
  | k+1 => tail b p k (by omega) ||| (b[p+k].toNat <<< (8*k))

elab "fastCensusSlice% " p:str a:num l:num : term => do
  let path := p.getString
  let (prev,buf) ← cache.get
  let bytes ← if prev == path then pure buf else do
    let data ← IO.FS.readBinFile path
    cache.set (path,data)
    pure data
  let start := a.getNat
  let size := l.getNat
  if h : start+size ≤ bytes.size then
    let count := size/8
    let low := words bytes start count (by omega)
    let high := tail bytes (start+8*count) (size%8) (by omega)
    return mkRawNatLit (low ||| (high <<< (64*count)))
  else throwError "census slice exceeds input"
end T20.CensusFastInput
