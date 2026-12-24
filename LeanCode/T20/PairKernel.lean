import T20.RoutingCore
namespace T20.Pair
open T20.Routing

def bias : Nat := 2^29
def pivot : Nat := 2^73
def ones (n : Nat) := ((1 <<< (80*n))-1)/(2^80-1)
def adj (m i : Nat) := bytes m (4*i) 4
def reach (m v : Nat) : Nat := Id.run do
  let mut u := 0
  for k in [0:20] do
    if v.testBit k then u := u ||| adj m k
  return u

def slot (m i j : Nat) : Nat := Id.run do
  let a := adj m i
  let b := adj m j
  if a.testBit j then return 0
  let c := a &&& b
  if c != 0 then
    let mut n := 0
    for k in [0:20] do
      if c.testBit k then n := n+1
    return (if reach m c &&& c != 0 then 5 else 1) + min 4 n
  let u := reach m a
  if u &&& b != 0 then return 1
  if u &&& reach m b != 0 then return 10
  return 11

def unpack (w packed : Nat) : Array Int := Id.run do
  let mut xs := #[]
  for i in [0:500] do
    let u := (packed >>> ((w+1)*i)) &&& ((1 <<< (w+1))-1)
    xs := xs.push (((u:Int)-(2^w:Int))*2^(15-w))
  return xs

def ranks : Array Nat := #[9,3,4,3,2,4]
def off : Array Nat := #[0,9,12,16,19,21]
def gram (v : Array Int) (l i j : Nat) : Int := Id.run do
  let mut z := 0
  for r in [off[l]!:off[l]!+ranks[l]!] do
    z := z+v[20*r+i]!*v[20*r+j]!
  return z

/-- Check the simultaneous signed column lower bound using 80-bit lanes. -/
def maskOK (n : Nat) (raw : Int) : Bool :=
  let o := ones n
  0 ≤ raw && raw.toNat < (1 <<< (80*n)) &&
    raw.toNat &&& ((2^80-pivot)*o) == pivot*o

def checkOne (n : Nat) (cols : Array Nat) (v : Array Int) (s i j : Nat) (fee : Int) : Bool := Id.run do
  let mut weighted : Int := (2^30:Int)*(cols[7*s]!:Int)
  let mut coeffSum : Int := 2^30
  let mut magnitude : Nat := 2^30
  let mut correction : Int := 0
  for l in [0:6] do
    let g := gram v l i j
    weighted := weighted + g*(cols[7*s+l+1]!:Int)
    coeffSum := coeffSum+g
    magnitude := magnitude+g.natAbs
    correction := correction + min 0 g
  return magnitude < 2^34 && maskOK n (weighted+((pivot:Int)-fee+correction-(bias:Int)*coeffSum)*(ones n:Int))

def checkGraph (m d w payload : Nat) (cols : Array Nat) (fees : Nat) : Bool := Id.run do
  if !(2 ≤ d && d ≤ 6 && 8 ≤ w && w ≤ 15 && cols.size == 84) then return false
  let v := unpack w payload
  let mut total : Int := 0
  for x in v do total := total-2^26*x*x
  let mut k := 0
  for i in [0:20] do
    for j in [i+1:20] do
      let fee : Int := (bytes fees (8*k) 8:Int)-2^63
      if !(checkOne (14*(1 <<< d)) cols v (slot m i j) i j fee) then return false
      total := total+fee
      k := k+1
  return 0 < total && total < 2^76 && (total/(2^14))*10^9 > 150881568334*2^42
end T20.Pair
