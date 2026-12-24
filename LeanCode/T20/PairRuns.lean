import T20.PairUnit
namespace T20.Pair
open T20.Routing
def ends : Nat := 0x131213111211131012101110130f120f110f100f130e120e110e100e0f0e130d120d110d100d0f0d0e0d130c120c110c100c0f0c0e0c0d0c130b120b110b100b0f0b0e0b0d0b0c0b130a120a110a100a0f0a0e0a0d0a0c0a0b0a13091209110910090f090e090d090c090b090a0913081208110810080f080e080d080c080b080a08090813071207110710070f070e070d070c070b070a070907080713061206110610060f060e060d060c060b060a0609060806070613051205110510050f050e050d050c050b050a05090508050705060513041204110410040f040e040d040c040b040a040904080407040604050413031203110310030f030e030d030c030b030a0309030803070306030503040313021202110210020f020e020d020c020b020a02090208020702060205020402030213011201110110010f010e010d010c010b010a010901080107010601050104010301020113001200110010000f000e000d000c000b000a00090008000700060005000400030002000100
def firstLabel (k : Nat) := bytes ends (2*k) 1
def secondLabel (k : Nat) := bytes ends (2*k+1) 1
def rankOf (i j : Nat) := i*(39-i)/2+j-i-1
set_option maxRecDepth 18000
set_option maxHeartbeats 0
theorem endpoint_order : ∀ i j : Fin 20, i < j → firstLabel (rankOf i.val j.val) = i.val ∧ secondLabel (rankOf i.val j.val) = j.val := by decide +kernel
theorem endpoint_full : ∀ k : Fin 190, firstLabel k < secondLabel k ∧ secondLabel k < 20 ∧ rankOf (firstLabel k) (secondLabel k) = k.val := by decide +kernel
structure GraphInput where
  mask : Nat
  width : Nat
  depth : Nat
  payload : Nat
  fees : Nat

def walkPairs (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, k => p k && walkPairs p n (k+1)

noncomputable def pairRuns (x : GraphInput) (cols : Array Nat) (lo count : Nat) : Bool :=
  CAP.frcN x.mask fun m => CAP.frcN x.width fun w => CAP.frcN (14*(1 <<< x.depth)) fun n =>
  CAP.frcN x.payload fun u => CAP.frcN x.fees fun fs =>
    walkPairs (fun k => CAP.frcN (firstLabel k) fun i => CAP.frcN (secondLabel k) fun j =>
      CAP.frcN (slot m i j) fun s => s < 12 && pairUnit u w i j n cols s ((bytes fs (8*k) 8:Int)-2^63)) count lo

def wordSum (stride mask : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, data => (data &&& mask) + wordSum stride mask n (data >>> stride)
def squareSum (stride mask centre : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, data =>
    let v := data &&& mask
    let z := (v-centre)+(centre-v)
    z*z + squareSum stride mask centre n (data >>> stride)

noncomputable def totalOK (x : GraphInput) : Bool :=
  CAP.frcN x.width fun w => CAP.frcN x.payload fun u => CAP.frcN x.fees fun fs =>
  CAP.frcN (wordSum 64 (2^64-1) 190 fs) fun sum =>
  CAP.frcN (squareSum (w+1) (2^(w+1)-1) (2^w) 500 u) fun squares =>
  let total : Int := (sum:Int)-190*2^63-(2^26:Int)*(squares:Int)*2^(2*(15-w))
  0<total && total<2^76 && (total/(2^14))*10^9 > 150881568334*2^42
end T20.Pair
