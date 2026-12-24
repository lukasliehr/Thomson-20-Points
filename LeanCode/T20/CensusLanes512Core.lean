import T20.CensusNetworkCore
namespace T20.PackedCensus.Lanes512
open CAP T20.PackedCensus.Net
noncomputable section
def units (n : Nat) := CAP.ones 512 n
def moveBits (p x s mask : Nat) := (x ||| (x <<< s)) &&& (p*mask)
def spreadCodes (p d x : Nat) :=
  if d ≥ 8 then x else
  frcN (moveBits p x 8 16711935) fun a =>
  frcN (moveBits p a 4 986895) fun b =>
  if d ≥ 4 then b else frcN (moveBits p b 2 3355443) fun c =>
  if d ≥ 2 then c else moveBits p c 1 5592405
def select (p c d s : Nat) :=
  let mask := if d=1 ∨ d=2 then 1023 else if d=16 then 15 else 255
  spreadCodes p d ((c >>> (10*s)) &&& (p*mask))
def stage (p g c d s : Nat) := frcN (select p c d s) fun m =>
  frcN (Net.toggle g (m*mask24) d) fun g' =>
    Net.toggle g' (((m*CAP.ones 23 20) &&& (p*mask24))*1048575) (24*d)
def route (n g c : Nat) := frcN (units n) fun p =>
  frcN (stage p g c 1 0) fun a => frcN (stage p a c 2 1) fun b =>
  frcN (stage p b c 4 2) fun t => frcN (stage p t c 8 3) fun u =>
  frcN (stage p u c 16 4) fun v => frcN (stage p v c 8 5) fun x =>
  frcN (stage p x c 4 6) fun y => frcN (stage p y c 2 7) fun z => stage p z c 1 8
end
end T20.PackedCensus.Lanes512
