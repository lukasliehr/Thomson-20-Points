import T20.CensusCacheData17
import T20.CensusCacheData18
import T20.CensusCacheData19
namespace T20.PackedCensus.ProfileCache
noncomputable section
def bank (n h : Nat) := if n=17 then table17 h else if n=18 then table18 h else if n=19 then table19 h else 0
def extract (row d : Nat) := if Nat.ble 4 d && Nat.blt d 20 then
  Nat.land (Nat.shiftRight row (9+8192*(d-4))) (CAP.mask 8000) else 0
end
end T20.PackedCensus.ProfileCache
