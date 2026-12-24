import T20.Chamber.MovePaid00
import T20.Chamber.MovePaid01
import T20.Chamber.MovePaid02
import T20.Chamber.MovePaid03
import T20.Chamber.MovePaid04
import T20.Chamber.MovePaid05
import T20.Chamber.MovePaid06
import T20.Chamber.MovePaid07
import T20.Chamber.MovePaid08
import T20.Chamber.MovePaid09
import T20.Chamber.MovePaid10
import T20.Chamber.MovePaid11
import T20.Chamber.MovePaid12
import T20.Chamber.MovePaid13
import T20.Chamber.MovePaid14
import T20.Chamber.MovePaid15
import T20.Chamber.MovePaid16
import T20.Chamber.MovePaid17
import T20.Chamber.MovePaid18
import T20.Chamber.MovePaid19
import T20.Chamber.MovePaid20
import T20.Chamber.MovePaid21
import T20.Chamber.MovePaid22
import T20.Chamber.MovePaid23
import T20.Chamber.MovePaid24
import T20.Chamber.MovePaid25
import T20.Chamber.MovePaid26
import T20.Chamber.MovePaid27
import T20.Chamber.MovePaid28
import T20.Chamber.MovePaid29
import T20.Chamber.MovePaid30
import T20.Chamber.MovePaid31
import T20.Chamber.MovePaid32

namespace T20.Chamber.Move
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all_nonedge_checks (r : Id) : recordOK r=true := by
  have whole (g : Fin 33) : ∀ i, recordOK (batch g i) = true := by
    fin_cases g
    · exact paid0
    · exact paid1
    · exact paid2
    · exact paid3
    · exact paid4
    · exact paid5
    · exact paid6
    · exact paid7
    · exact paid8
    · exact paid9
    · exact paid10
    · exact paid11
    · exact paid12
    · exact paid13
    · exact paid14
    · exact paid15
    · exact paid16
    · exact paid17
    · exact paid18
    · exact paid19
    · exact paid20
    · exact paid21
    · exact paid22
    · exact paid23
    · exact paid24
    · exact paid25
    · exact paid26
    · exact paid27
    · exact paid28
    · exact paid29
    · exact paid30
    · exact paid31
    · exact paid32

  let g : Fin 33 := ⟨r.val/8,by omega⟩
  let p : Fin 8 := ⟨r.val%8,by omega⟩
  have h : batch g p = r := by
    ext
    change (r.val/8*8+r.val%8)%263 = r.val
    omega
  rw [←h]
  exact whole _ _
#print axioms all_nonedge_checks
end T20.Chamber.Move
