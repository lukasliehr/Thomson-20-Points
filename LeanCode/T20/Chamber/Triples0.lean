import T20.Chamber.Bucket0Q00
import T20.Chamber.Bucket0Q01
import T20.Chamber.Bucket0Q02
import T20.Chamber.Bucket0Q03
import T20.Chamber.Bucket0Q04
import T20.Chamber.Bucket0Q05
import T20.Chamber.Bucket0Q06
import T20.Chamber.Bucket0Q07
import T20.Chamber.Bucket0Q08
import T20.Chamber.Bucket0Q09
import T20.Chamber.Bucket0Q10
import T20.Chamber.Bucket0Q11
import T20.Chamber.Bucket0Q12
import T20.Chamber.Bucket0Q13
import T20.Chamber.Bucket0Q14
import T20.Chamber.Bucket0Q15
import T20.Chamber.Bucket0Q16
import T20.Chamber.Bucket0Q17
import T20.Chamber.Bucket0Q18
import T20.Chamber.Bucket0Q19
import T20.Chamber.Bucket0Q20
import T20.Chamber.Bucket0Q21
import T20.Chamber.Bucket0Q22
import T20.Chamber.Bucket0Q23
import T20.Chamber.Bucket0Q24
import T20.Chamber.Bucket0Q25
import T20.Chamber.Bucket0Q26
import T20.Chamber.Bucket0Q27
import T20.Chamber.Bucket0Q28
import T20.Chamber.Bucket0Q29
import T20.Chamber.Moments0

namespace T20.Chamber.Price.Source0
open T20.Chamber.Sums Tri
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

theorem checkedTriples : Triples 0 book0 data edges := by
  have hb : routed.Valid data := bankOK
  apply Tri.sound range0 hb geometric Tri.edges0
  apply Tri.every
  intro j
  fin_cases j
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
#print axioms checkedTriples
end
end T20.Chamber.Price.Source0
