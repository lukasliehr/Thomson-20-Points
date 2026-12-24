import T20.Rank.Meet0
import T20.Rank.Meet1
import T20.Rank.Meet2
import T20.Rank.Meet3
import T20.Rank.Meet4
import T20.Rank.Meet5
import T20.Rank.Meet6
import T20.Rank.Meet7
namespace T20.Rank
private theorem choose_slab (g : Fin 8) (a : Fin 12) (b : Fin 96) :
    let i : Fin 96 := ⟨12*g.val+a.val,by omega⟩
    i≤b → meetOK i b := by
  fin_cases g
  · exact pairSlab0 a b
  · exact pairSlab1 a b
  · exact pairSlab2 a b
  · exact pairSlab3 a b
  · exact pairSlab4 a b
  · exact pairSlab5 a b
  · exact pairSlab6 a b
  · exact pairSlab7 a b
theorem all_meets (i j : Fin 96) (h : i≤j) : meetOK i j := by
  let g : Fin 8 := ⟨i.val/12,by omega⟩
  let a : Fin 12 := ⟨i.val%12,Nat.mod_lt _ (by decide)⟩
  have eq : (⟨12*g.val+a.val,by omega⟩ : Fin 96)=i := Fin.ext (Nat.div_add_mod _ _)
  have q := choose_slab g a j
  dsimp only at q
  simpa only [eq] using q (eq ▸ h)
#print axioms all_meets
end T20.Rank
