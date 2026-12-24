import T20.Chamber.MoveRanges00
import T20.Chamber.MoveRanges01
import T20.Chamber.MoveRanges02
import T20.Chamber.MoveRanges03
import T20.Chamber.MoveRanges04
import T20.Chamber.MoveRanges05
import T20.Chamber.MoveRanges06
import T20.Chamber.MoveRanges07
import T20.Chamber.MoveRanges08
import T20.Chamber.MoveRanges09
import T20.Chamber.MoveRanges10
import T20.Chamber.MoveRanges11
import T20.Chamber.MoveRanges12
import T20.Chamber.MoveRanges13
import T20.Chamber.MoveRanges14
import T20.Chamber.MoveRanges15
import T20.Chamber.MoveRanges16
import T20.Chamber.MoveRanges17
import T20.Chamber.MoveRanges18
import T20.Chamber.MoveRanges19
import T20.Chamber.MoveRanges20
import T20.Chamber.MoveRanges21
import T20.Chamber.MoveRanges22
import T20.Chamber.MoveRanges23
import T20.Chamber.MoveRanges24
import T20.Chamber.MoveRanges25
import T20.Chamber.MoveRanges26
import T20.Chamber.MoveRanges27
import T20.Chamber.MoveRanges28
import T20.Chamber.MoveRanges29
import T20.Chamber.MoveRanges30
import T20.Chamber.MoveRanges31
import T20.Chamber.MoveRanges32

namespace T20.Chamber.Move
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all_domains (r : Id) : aligned r ∧ ∀ p, bandCheck r p := by
  have whole (g : Fin 33) : ∀ j, aligned (batch g j) ∧ ∀ p, bandCheck (batch g j) p := by
    fin_cases g
    · exact group0
    · exact group1
    · exact group2
    · exact group3
    · exact group4
    · exact group5
    · exact group6
    · exact group7
    · exact group8
    · exact group9
    · exact group10
    · exact group11
    · exact group12
    · exact group13
    · exact group14
    · exact group15
    · exact group16
    · exact group17
    · exact group18
    · exact group19
    · exact group20
    · exact group21
    · exact group22
    · exact group23
    · exact group24
    · exact group25
    · exact group26
    · exact group27
    · exact group28
    · exact group29
    · exact group30
    · exact group31
    · exact group32

  let g : Fin 33 := ⟨r.val/8,by omega⟩
  let p : Fin 8 := ⟨r.val%8,by omega⟩
  have h : batch g p = r := by
    ext
    change (r.val/8*8+r.val%8)%263 = r.val
    omega
  rw [←h]
  exact whole _ _
#print axioms all_domains
end T20.Chamber.Move
