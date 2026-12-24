import T20.GlobalCases
import T20.TerminalDomainData

namespace T20.TerminalDomain
open Routing
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def record : Fin 6 → Terminal := ![terminal0,terminal1,terminal2,terminal3,terminal4,terminal5]
def mask : Fin 6 → Nat := ![mask0,mask1,mask2,mask3,mask4,mask5]
private def agreesAt (k : Fin 6) (a : Addressed) :=
  let n := (record k).index
  if a.block.first ≤ n ∧ n < a.block.first+a.block.size then
    bytes a.block.masks (80*(n-a.block.first)) 80 == mask k
  else true

private theorem compare_all : ∀ k : Fin 6, addressed.all (agreesAt k) = true := by decide +kernel

theorem mask_of_terminal (p : CensusPosition) (k : Fin 6) (h : p.isTerminal (record k)) :
    p.mask = mask k := by
  have idx : (record k).index = p.b.block.first+p.i := congrArg Prod.fst h
  have c := List.all_eq_true.mp (compare_all k) p.b p.member
  have inside := p.inside
  simp [agreesAt,idx,inside] at c
  exact c
#print axioms mask_of_terminal
end
end T20.TerminalDomain
