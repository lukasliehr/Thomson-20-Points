import T20.Rank.Paid00
import T20.Rank.Paid01
import T20.Rank.Paid02
import T20.Rank.Paid03
import T20.Rank.Paid04
import T20.Rank.Paid05
import T20.Rank.Paid06
import T20.Rank.Paid07
import T20.Rank.Paid08
import T20.Rank.Paid09
import T20.Rank.Paid10
import T20.Rank.Paid11
import T20.Rank.Paid12
import T20.Rank.Paid13
import T20.Rank.Paid14
import T20.Rank.Paid15
import T20.Rank.Paid16
import T20.Rank.Paid17
import T20.Rank.Paid18
import T20.Rank.Paid19
import T20.Rank.Paid20
import T20.Rank.Paid21
import T20.Rank.Paid22
import T20.Rank.Paid23
import T20.Rank.Paid24
import T20.Rank.Paid25
import T20.Rank.Paid26
import T20.Rank.Paid27
import T20.Rank.Paid28
import T20.Rank.Paid29
import T20.Rank.Paid30
import T20.Rank.Paid31
import T20.Rank.Paid32
import T20.Rank.Paid33
import T20.Rank.Paid34
import T20.Rank.Paid35
import T20.Rank.Paid36
import T20.Rank.Paid37
import T20.Rank.Paid38
import T20.Rank.Paid39
import T20.Rank.Paid40
import T20.Rank.Paid41
import T20.Rank.Paid42
import T20.Rank.Paid43
import T20.Rank.Paid44
import T20.Rank.Paid45
import T20.Rank.Paid46
import T20.Rank.Paid47
import T20.Rank.Paid48
import T20.Rank.Paid49
import T20.Rank.Paid50
import T20.Rank.Paid51
import T20.Rank.Paid52
import T20.Rank.Paid53
import T20.Rank.Paid54
import T20.Rank.Paid55
import T20.Rank.Paid56
import T20.Rank.Paid57
import T20.Rank.Paid58
import T20.Rank.Paid59
import T20.Rank.Paid60
import T20.Rank.Paid61
import T20.Rank.Paid62
import T20.Rank.Paid63
import T20.Rank.Paid64
import T20.Rank.Paid65
import T20.Rank.Paid66
import T20.Rank.Paid67
import T20.Rank.Paid68
import T20.Rank.Paid69
import T20.Rank.Paid70
import T20.Rank.Paid71
import T20.Rank.Paid72
import T20.Rank.Paid73
import T20.Rank.Paid74
import T20.Rank.Paid75
import T20.Rank.Paid76
import T20.Rank.Paid77
import T20.Rank.Paid78
import T20.Rank.Paid79
import T20.Rank.Paid80
import T20.Rank.Paid81
import T20.Rank.Paid82
import T20.Rank.Paid83
import T20.Rank.Paid84
import T20.Rank.Paid85
import T20.Rank.Paid86
import T20.Rank.Paid87
import T20.Rank.Paid88
import T20.Rank.Paid89
import T20.Rank.Paid90
import T20.Rank.Paid91
import T20.Rank.Paid92
import T20.Rank.Paid93
import T20.Rank.Paid94
import T20.Rank.Paid95
import T20.Rank.Paid96
import T20.Rank.Paid97
namespace T20.Rank
set_option maxRecDepth 30000
private theorem all_full (q : Fin 97) (j : Fin 12) : recordOK ⟨12*q.val+j.val,by omega⟩=true := by
  fin_cases q
  · exact paidGroup0 j
  · exact paidGroup1 j
  · exact paidGroup2 j
  · exact paidGroup3 j
  · exact paidGroup4 j
  · exact paidGroup5 j
  · exact paidGroup6 j
  · exact paidGroup7 j
  · exact paidGroup8 j
  · exact paidGroup9 j
  · exact paidGroup10 j
  · exact paidGroup11 j
  · exact paidGroup12 j
  · exact paidGroup13 j
  · exact paidGroup14 j
  · exact paidGroup15 j
  · exact paidGroup16 j
  · exact paidGroup17 j
  · exact paidGroup18 j
  · exact paidGroup19 j
  · exact paidGroup20 j
  · exact paidGroup21 j
  · exact paidGroup22 j
  · exact paidGroup23 j
  · exact paidGroup24 j
  · exact paidGroup25 j
  · exact paidGroup26 j
  · exact paidGroup27 j
  · exact paidGroup28 j
  · exact paidGroup29 j
  · exact paidGroup30 j
  · exact paidGroup31 j
  · exact paidGroup32 j
  · exact paidGroup33 j
  · exact paidGroup34 j
  · exact paidGroup35 j
  · exact paidGroup36 j
  · exact paidGroup37 j
  · exact paidGroup38 j
  · exact paidGroup39 j
  · exact paidGroup40 j
  · exact paidGroup41 j
  · exact paidGroup42 j
  · exact paidGroup43 j
  · exact paidGroup44 j
  · exact paidGroup45 j
  · exact paidGroup46 j
  · exact paidGroup47 j
  · exact paidGroup48 j
  · exact paidGroup49 j
  · exact paidGroup50 j
  · exact paidGroup51 j
  · exact paidGroup52 j
  · exact paidGroup53 j
  · exact paidGroup54 j
  · exact paidGroup55 j
  · exact paidGroup56 j
  · exact paidGroup57 j
  · exact paidGroup58 j
  · exact paidGroup59 j
  · exact paidGroup60 j
  · exact paidGroup61 j
  · exact paidGroup62 j
  · exact paidGroup63 j
  · exact paidGroup64 j
  · exact paidGroup65 j
  · exact paidGroup66 j
  · exact paidGroup67 j
  · exact paidGroup68 j
  · exact paidGroup69 j
  · exact paidGroup70 j
  · exact paidGroup71 j
  · exact paidGroup72 j
  · exact paidGroup73 j
  · exact paidGroup74 j
  · exact paidGroup75 j
  · exact paidGroup76 j
  · exact paidGroup77 j
  · exact paidGroup78 j
  · exact paidGroup79 j
  · exact paidGroup80 j
  · exact paidGroup81 j
  · exact paidGroup82 j
  · exact paidGroup83 j
  · exact paidGroup84 j
  · exact paidGroup85 j
  · exact paidGroup86 j
  · exact paidGroup87 j
  · exact paidGroup88 j
  · exact paidGroup89 j
  · exact paidGroup90 j
  · exact paidGroup91 j
  · exact paidGroup92 j
  · exact paidGroup93 j
  · exact paidGroup94 j
  · exact paidGroup95 j
  · exact paidGroup96 j
theorem all_nonedge_checks (r : Fin 1169) : recordOK r=true := by
  by_cases full : r.val<1164
  · let q : Fin 97 := ⟨r.val/12,by omega⟩
    let j : Fin 12 := ⟨r.val%12,Nat.mod_lt _ (by decide)⟩
    have eq : (⟨12*q.val+j.val,by omega⟩:Fin 1169)=r := Fin.ext (Nat.div_add_mod _ _)
    exact eq ▸ all_full q j
  · let j : Fin 5 := ⟨r.val-1164,by omega⟩
    have eq : (⟨1164+j.val,by omega⟩:Fin 1169)=r := Fin.ext (by dsimp [j]; omega)
    exact eq ▸ paidGroup97 j
#print axioms all_nonedge_checks
end T20.Rank
