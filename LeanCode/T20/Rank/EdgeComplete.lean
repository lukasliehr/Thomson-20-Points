import T20.Rank.EdgeBlock00
import T20.Rank.EdgeBlock01
import T20.Rank.EdgeBlock02
import T20.Rank.EdgeBlock03
import T20.Rank.EdgeBlock04
import T20.Rank.EdgeBlock05
import T20.Rank.EdgeBlock06
import T20.Rank.EdgeBlock07
import T20.Rank.EdgeBlock08
import T20.Rank.EdgeBlock09
import T20.Rank.EdgeBlock10
import T20.Rank.EdgeBlock11
import T20.Rank.EdgeBlock12
import T20.Rank.EdgeBlock13
import T20.Rank.EdgeBlock14
import T20.Rank.EdgeBlock15
namespace T20.Rank.Edge128
private theorem anyGroup (g : Fin 16) (k : Fin 8) : Floors ⟨8*g.val+k.val,by omega⟩ := by
  fin_cases g
  · exact pass0 k
  · exact pass1 k
  · exact pass2 k
  · exact pass3 k
  · exact pass4 k
  · exact pass5 k
  · exact pass6 k
  · exact pass7 k
  · exact pass8 k
  · exact pass9 k
  · exact pass10 k
  · exact pass11 k
  · exact pass12 k
  · exact pass13 k
  · exact pass14 k
  · exact pass15 k
theorem all_edges (x : Fin 128) : Floors x := by
  let g : Fin 16 := ⟨x.val/8,by omega⟩
  let k : Fin 8 := ⟨x.val%8,Nat.mod_lt _ (by decide)⟩
  have eq : (⟨8*g.val+k.val,by omega⟩:Fin 128)=x := Fin.ext (Nat.div_add_mod _ _)
  exact eq ▸ anyGroup g k
#print axioms all_edges
end T20.Rank.Edge128
