import Lean.Elab.Term
import Init.Omega

namespace T20.Rank.Bulk.RawInput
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


/-- Keep only the requested line bins, reading each row from its original
248-pair stride. The only data entering the proof are Nat literals. -/
elab "rankLineWord% " p:str a:num l:num : term => do
  let path := p.getString
  let (prev,buf) ← cache.get
  let bytes ← if prev == path then pure buf else do
    let data ← IO.FS.readBinFile path
    cache.set (path,data)
    pure data
  let row := a.getNat
  let width := l.getNat
  unless width=120 || width=248 do throwError "unexpected line count"
  let mut v : Nat := 0
  for z in [:108] do
    let j := 107-z
    let off := 16*248*(108*row+j)
    if h : off+8*(2*width) ≤ bytes.size then
      let x := words bytes off (2*width) h
      v := (v <<< (128*width)) ||| x
    else throwError "line outside table"
  return mkRawNatLit v
end T20.Rank.Bulk.RawInput
