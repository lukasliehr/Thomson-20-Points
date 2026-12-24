import Lean.Elab.Term

/-! Read-only term elaborator. Only an ordinary natural-number literal enters proofs.
Slice lengths are present separately in the model, including trailing zero bytes. -/
namespace T20.Rank.BatchInput
open Lean Elab Term

private partial def little (b : ByteArray) (start size : Nat) : Nat :=
  if size ≤ 7 then Id.run do
    let mut n : UInt64 := 0
    for i in [0:size] do
      n := n ||| ((b[start+i]!).toUInt64 <<< (8*i).toUInt64)
    return n.toNat
  else
    let half := size / 2
    little b start half ||| (little b (start + half) (size - half) <<< (8*half))

private initialize cachedFiles : IO.Ref (List (String × ByteArray)) ← IO.mkRef []

private def readFixed (path : String) : IO ByteArray := do
  let cache ← cachedFiles.get
  if let some (_, bytes) := cache.find? (fun (name, _) => name == path) then
    return bytes
  else
    let bytes ← IO.FS.readBinFile path
    cachedFiles.set ((path,bytes) :: cache)
    return bytes

elab "batchSlice% " p:str a:num l:num : term => do
  let b ← readFixed p.getString
  let start := a.getNat
  let size := l.getNat
  unless start + size ≤ b.size do throwError "byte slice outside source"
  return mkRawNatLit (little b start size)
end T20.Rank.BatchInput
