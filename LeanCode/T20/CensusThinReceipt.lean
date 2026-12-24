import T20.CensusThinTables
namespace T20.PackedCensus.Thin
inductive Covered (src dst : Nat → Nat) (n count : Nat) : Nat → Nat → Prop
  | checked {base len bounds bytes : Nat} :
    block src dst count n base len bounds bytes=true → Covered src dst n count base (base+len)
  | join {a b c : Nat} : Covered src dst n count a b → Covered src dst n count b c → Covered src dst n count a c
end T20.PackedCensus.Thin
