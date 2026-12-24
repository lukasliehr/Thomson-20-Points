import T20.CensusThinTable17
import T20.CensusThinTable18
import T20.CensusThinTable19
namespace T20.PackedCensus.Thin
noncomputable section
def centers (n h : Nat) := if n=17 then masks17 h else if n=18 then masks18 h else if n=19 then masks19 h else 0
def patterns (n h d : Nat) := if d<32 then
  if n=17 then tree17 (32*h+d) else if n=18 then tree18 (32*h+d) else if n=19 then tree19 (32*h+d) else 0
  else 0
def block := replay patterns centers
end
end T20.PackedCensus.Thin
