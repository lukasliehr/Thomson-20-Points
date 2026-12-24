import T20.CensusThinKernel
namespace T20.PackedCensus.Fused
open CAP CAP.Enum
noncomputable section
def tagVal (k i m a : Nat) := k + (m <<< 20) + (a <<< 40) + (i <<< 60)
def compactTag (jobs total j k i m a : Nat) := Nat.blt j total &&
  Nat.beq (Nat.land (Thin.job jobs j) (CAP.mask 65)) (tagVal k i m a)
end
end T20.PackedCensus.Fused
