import T20.FaceQueueJoin
namespace T20.FaceRate
open Routing
noncomputable section
def units (w n : Nat) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def folds (x : Nat) :=
  let y := x ||| (x >>> 4)
  let z := y ||| (y >>> 2)
  z ||| (z >>> 1)
def evenEmpty (n x : Nat) := let u := units 16 n; (folds x ^^^ u) &&& u
def zeroCount (n x : Nat) := (evenEmpty ((n+1)/2) x) % 65535 + (evenEmpty (n/2) (x >>> 8)) % 65535
def layer (n raw rates next : Nat) := CAP.frcN raw fun v => CAP.frcN (units 8 n) fun u =>
    n < 8192 && v &&& (224*u) == 0 && (v+(125-rates)*u) &&& (128*u) == 0 &&
      8*zeroCount n v == next
def positive (record : Nat) (i : Nat) := let p := bytes record (10+16*i) 8
  let d := bytes record (18+16*i) 8
  0<p && p<2^61 && 0<d && d<2^61
def recOK (grid len record : Nat) := CAP.frcN record fun r =>
  let nr := bytes r 0 2
  let n0 := bytes r 2 2
  let n1 := bytes r 4 2
  let n2 := bytes r 6 2
  let n3 := bytes r 8 2
  let base := 10+16*nr
  nr < 30 && (List.range nr).all (positive r) && n0==512 && base+n0+n1+n2+n3==len &&
    (16 < grid || n2 == 0) && (32 < grid || n3 == 0) &&
    layer n0 (bytes r base n0) nr n1 &&
    layer n1 (bytes r (base+n0) n1) nr n2 &&
    layer n2 (bytes r (base+n0+n1) n2) nr n3 &&
    layer n3 (bytes r (base+n0+n1+n2) n3) nr 0
structure Page where
  original : FaceQueue.Page
  ix : Nat
  data : Nat
def check (p : Page) (f : Nat) := CAP.frcN (bytes p.ix (4*f) 4) fun start =>
  CAP.frcN (bytes p.ix (4*(f+1)) 4) fun stop =>
  start<stop && recOK (bytes p.original.address (126*(f/36)+16) 1) (stop-start) (bytes p.data start (stop-start))
def checkPart (p : Page) (first size : Nat) := (List.range size).all fun j => check p (first+j)
end
end T20.FaceRate
