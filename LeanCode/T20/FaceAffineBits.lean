import T20.FaceAffineBits0
import T20.FaceAffineBits1
import T20.FaceAffineBits2
import T20.FaceAffineBits3
import T20.FaceAffineBits4
import T20.FaceAffineBits5
import T20.FaceAffineBits6
import T20.FaceAffineBits7
namespace T20.FaceBanks.Scatter
set_option maxRecDepth 60000
theorem all_checked (q : Fin 64) : checks q.val=true := by
  fin_cases q
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
theorem back_to_input (q : Fin 64) (b : Nat) (bound : b<560) : trace 6 (560*q.val+b)=target q.val b :=
  beq_iff_eq.mp ((CAP.Enum.allBelow_iff _ _).mp (all_checked q) b bound)
#print axioms back_to_input
end T20.FaceBanks.Scatter
