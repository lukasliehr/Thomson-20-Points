import T20.CensusNetworkCore
namespace T20.PackedCensus.Net
open CAP CAP.Enum
noncomputable section

def wire (m d j : Nat) :=
  if m.testBit j then j+d else if Nat.ble d j && m.testBit (j-d) then j-d else j

def ctrl (m d j out : Nat) :=
  let low := m.testBit j
  let high := Nat.ble d j && m.testBit (j-d)
  (!(low && high)) && Nat.beq (wire m d j) out

def testWires (d m cm rm : Nat) := allBelow (fun i => frcN (wire m d i) fun a =>
  Nat.blt a 20 && Nat.beq (wire m d a) i && allBelow (fun j => frcN (24*i+j) fun k =>
    ctrl cm d k (24*i+wire m d j) && ctrl rm (24*d) k (24*a+j)) 20) 20


def withInputs (a b : Nat) (F : Nat → Nat → Bool) := frcN a fun x => frcN b (F x)
theorem withInputs_eq (a b : Nat) (F : Nat → Nat → Bool) : withInputs a b F = F a b := rfl

def validMask (d m : Nat) := withInputs (m*mask24) (spread m*1048575) (testWires d m)

def checked (d c : Nat) := frcN (layerMask d c) fun m => validMask d m
def block (d start size : Nat) := allBelow (fun j => checked d (start+j)) size
def Codes (d lo hi : Nat) := ∀ c, lo ≤ c → c < hi → checked d c = true

theorem Codes.block {d s n} (h : block d s n = true) : Codes d s (s+n) := by
  intro c lo hi
  have e := (allBelow_iff _ _).mp h (c-s) (by omega)
  simpa only [show s+(c-s)=c by omega] using e
theorem Codes.join {d a b c} (h : Codes d a b) (g : Codes d b c) : Codes d a c :=
  fun i hi ht => if lt : i<b then h i hi lt else g i (Nat.le_of_not_lt lt) ht
end
end T20.PackedCensus.Net
