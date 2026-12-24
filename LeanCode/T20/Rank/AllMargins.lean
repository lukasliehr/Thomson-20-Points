import T20.Rank.MarginBlock00
import T20.Rank.MarginBlock01
import T20.Rank.MarginBlock02
import T20.Rank.MarginBlock03
import T20.Rank.MarginBlock04
import T20.Rank.MarginBlock05
import T20.Rank.MarginBlock06
import T20.Rank.MarginBlock07
import T20.Rank.MarginBlock08
import T20.Rank.MarginBlock09
import T20.Rank.MarginBlock10
import T20.Rank.MarginBlock11
import T20.Rank.MarginBlock12
import T20.Rank.MarginBlock13
import T20.Rank.MarginBlock14
import T20.Rank.MarginBlock15
import T20.Rank.MarginBlock16
import T20.Rank.MarginBlock17
import T20.Rank.MarginBlock18
import T20.Rank.MarginBlock19
import T20.Rank.MarginBlock20
import T20.Rank.MarginBlock21
import T20.Rank.MarginBlock22
import T20.Rank.MarginBlock23
import T20.Rank.MarginBlock24
import T20.Rank.MarginBlock25
import T20.Rank.MarginBlock26
import T20.Rank.MarginBlock27
import T20.Rank.MarginBlock28
import T20.Rank.MarginBlock29
import T20.Rank.MarginBlock30
import T20.Rank.MarginBlock31
import T20.Rank.MarginBlock32
import T20.Rank.MarginBlock33
import T20.Rank.MarginBlock34
import T20.Rank.MarginBlock35
import T20.Rank.MarginBlock36
import T20.Rank.MarginBlock37
import T20.Rank.MarginBlock38
import T20.Rank.MarginBlock39
import T20.Rank.MarginBlock40
import T20.Rank.MarginBlock41
import T20.Rank.MarginBlock42
import T20.Rank.MarginBlock43
import T20.Rank.MarginBlock44
import T20.Rank.MarginBlock45
import T20.Rank.MarginBlock46
import T20.Rank.MarginBlock47
import T20.Rank.MarginBlock48
namespace T20.Rank
private theorem before (g : Fin 48) (k : Fin 24) : marginsPass ⟨24*g.val+k.val,by omega⟩=true := by
  fin_cases g
  · exact mgroup0 k
  · exact mgroup1 k
  · exact mgroup2 k
  · exact mgroup3 k
  · exact mgroup4 k
  · exact mgroup5 k
  · exact mgroup6 k
  · exact mgroup7 k
  · exact mgroup8 k
  · exact mgroup9 k
  · exact mgroup10 k
  · exact mgroup11 k
  · exact mgroup12 k
  · exact mgroup13 k
  · exact mgroup14 k
  · exact mgroup15 k
  · exact mgroup16 k
  · exact mgroup17 k
  · exact mgroup18 k
  · exact mgroup19 k
  · exact mgroup20 k
  · exact mgroup21 k
  · exact mgroup22 k
  · exact mgroup23 k
  · exact mgroup24 k
  · exact mgroup25 k
  · exact mgroup26 k
  · exact mgroup27 k
  · exact mgroup28 k
  · exact mgroup29 k
  · exact mgroup30 k
  · exact mgroup31 k
  · exact mgroup32 k
  · exact mgroup33 k
  · exact mgroup34 k
  · exact mgroup35 k
  · exact mgroup36 k
  · exact mgroup37 k
  · exact mgroup38 k
  · exact mgroup39 k
  · exact mgroup40 k
  · exact mgroup41 k
  · exact mgroup42 k
  · exact mgroup43 k
  · exact mgroup44 k
  · exact mgroup45 k
  · exact mgroup46 k
  · exact mgroup47 k
theorem all_margins (r : Fin 1169) : marginsPass r=true := by
  by_cases h : r.val<1152
  · let g : Fin 48 := ⟨r.val/24,by omega⟩
    let k : Fin 24 := ⟨r.val%24,Nat.mod_lt _ (by decide)⟩
    have eq : (⟨24*g.val+k.val,by omega⟩ : Fin 1169)=r := Fin.ext (Nat.div_add_mod _ _)
    exact eq ▸ before g k
  · let k : Fin 17 := ⟨r.val-1152,by omega⟩
    have eq : (⟨1152+k.val,by omega⟩:Fin 1169)=r := Fin.ext (by dsimp [k]; omega)
    exact eq ▸ mgroup48 k
#print axioms all_margins
end T20.Rank
