import T20.OctaPairExpansion
namespace T20.Octa.PairExpansion
noncomputable section
def Z (k : Fin 12) (i c : Fin 20) := sdig 64 (FactorData.zonalRows[k.val]!)[i.val]! c.val
def ZonalMatch (i j : Fin 20) : Prop := ∀ k : Fin 12,
  PairData.zonalPair[12*TerminalDomain.pairIndex i j+k.val]! = ∑ c : Fin 20, Z k i c*Z k j c
instance (i j : Fin 20) : Decidable (ZonalMatch i j) := inferInstanceAs (Decidable (∀ k : Fin 12, _))
end
end T20.Octa.PairExpansion
