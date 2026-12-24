import T20.RoutingInput

namespace T20.Routing

def bytes (n off len : Nat) : Nat := (n >>> (8*off)) &&& ((1 <<< (8*len))-1)

private def reverseLow : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k+1, n, acc => reverseLow k (n >>> 1) (acc*2 + (n &&& 1))

/-- Graph6 payload (without its two final pad bits), directly from the 20 little-endian UInt32 masks. -/
def graphKey (row : Nat) : Nat := Id.run do
  let mut key := 0
  let mut v := row
  for j in [0:20] do
    key := (key <<< j) ||| reverseLow j (v &&& 0xffffffff) 0
    v := v >>> 32
  return key

/-- Decode an entire 34-byte graph6 record, including the order byte and line ending. -/
def graph6 (raw : Nat) : Option Nat := do
  guard (bytes raw 0 1 == 83 && raw >>> 264 == 10)
  let mut n := 0
  for j in [1:33] do
    let b := bytes raw j 1
    guard (63 ≤ b && b < 127)
    n := n*64 + (b-63)
  guard (n % 4 == 0)
  return n / 4

structure Terminal where
  index : Nat
  sourceRow : Nat
  record : Nat
  key : Nat
  deriving Repr, DecidableEq

structure Totals where
  rows : Nat
  pairs : Nat
  faces : Nat
  leaves : Nat
  reserved : Nat
  pairBytes : Nat
  faceBytes : Nat
  deriving DecidableEq, Repr

structure Block where
  size : Nat
  masks : Nat
  keys : Nat
  routes : Nat
  pairSize : Nat
  pairData : Nat
  faceSize : Nat
  faceData : Nat
  first : Nat
  pairStart : Nat
  faceStart : Nat

private def lane (x i : Nat) := bytes x i 1
private def putLane (x i old v : Nat) := x - (old <<< (8*i)) + (v <<< (8*i))
def top : Nat := 64 * ((256^54-1)/255)

/-- Validate high-child-first tree serialization, all cuts, the lengths of all packed
leaves and the exact end of this face record. Payload values are used by C18. -/
def tree : Nat → List (Nat × Nat) → Nat → Nat → Nat → Nat → Option Nat
  | _, [], data, pos, stop, leaves => if pos == stop && data >>> (8*stop) == 0 then some leaves else none
  | 0, _ :: _, _, _, _, _ => none
  | fuel+1, (lo,hi)::pending, data, pos, stop, leaves => do
    guard (pos+3 ≤ stop)
    let tag := bytes data pos 1
    let a := bytes data (pos+1) 1
    let b := bytes data (pos+2) 1
    if tag == 0 then
      guard (a < 8 && 8 ≤ b && b ≤ 21)
      let fields := if a < 4 then 736 else 952
      let next := pos+3+(fields*(b+2)+7)/8
      guard (next ≤ stop)
      tree fuel pending data next stop (leaves+1)
    else
      guard (tag == 1 && a < 54 && lane lo a < b && b < lane hi a)
      let high := (putLane lo a (lane lo a) b, hi)
      let low := (lo, putLane hi a (lane hi a) b)
      tree fuel (high::low::pending) data (pos+3) stop leaves

/-- Check a contiguous piece of both actual binary streams, comparing the independent
packed key and route bytes at every census position. Code 0 is a pair comparison,
1 is a face comparison, and codes 2 through 7 reserve the six full graph keys. -/
def checkBlock (ends : List Terminal) (base : Totals) (b : Block) : Option Totals := do
  guard (base.rows == b.first && base.pairBytes == b.pairStart && base.faceBytes == b.faceStart)
  let mut t := base
  let mut p := 0
  let mut f := 0
  for i in [0:b.size] do
    let key := bytes b.keys (24*i) 24
    guard (key == graphKey (bytes b.masks (80*i) 80))
    guard (p < b.pairSize)
    let header := bytes b.pairData p 1
    let route := bytes b.routes i 1
    let term := ends.findIdx? (fun x => x.key == key)
    if header != 0 then
      let d := header / 16
      let w := header % 16
      guard (2 ≤ d && d ≤ 6 && 8 ≤ w && route == 0 && term.isNone)
      let bits := 500*(w+1)
      let len := (bits+7)/8
      p := p+1+len
      guard (p ≤ b.pairSize)
      if bits%8 != 0 then
        guard (bytes b.pairData (p-1) 1 < (1 <<< (bits%8)))
      t := {t with pairs := t.pairs+1}
    else
      p := p+1
      match term with
      | some j =>
        guard (route == j+2 && (ends[j]?).any (fun e => e.index == t.rows))
        t := {t with reserved := t.reserved+1}
      | none =>
        guard (route == 1 && f+4 ≤ b.faceSize)
        let size := bytes b.faceData f 4
        guard (0 < size && f+4+size ≤ b.faceSize)
        let n ← tree (size/3+1) [(0,top)] (bytes b.faceData (f+4) size) 0 size 0
        f := f+4+size
        t := {t with faces := t.faces+1, leaves := t.leaves+n}
    t := {t with rows := t.rows+1}
  guard (p == b.pairSize && f == b.faceSize)
  return {t with pairBytes := base.pairBytes+p, faceBytes := base.faceBytes+f}

/-- Composable traversal from an initial state to the final counts and both EOFs. -/
inductive Replay (ends : List Terminal) : Totals → List Block → Totals → Prop where
  | nil (x) : Replay ends x [] x
  | cons {x y z b bs} : checkBlock ends x b = some y → Replay ends y bs z → Replay ends x (b::bs) z

theorem Replay.append {e x y z a b} (ha : Replay e x a y) (hb : Replay e y b z) :
    Replay e x (a ++ b) z := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h (ih hb)

end T20.Routing
