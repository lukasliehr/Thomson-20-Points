import T20.Chamber.Bucket1Q00
import T20.Chamber.Bucket1Q01
import T20.Chamber.Bucket1Q02
import T20.Chamber.Bucket1Q03
import T20.Chamber.Bucket1Q04
import T20.Chamber.Bucket1Q05
import T20.Chamber.Bucket1Q06
import T20.Chamber.Bucket1Q07
import T20.Chamber.Bucket1Q08
import T20.Chamber.Bucket1Q09
import T20.Chamber.Bucket1Q10
import T20.Chamber.Bucket1Q11
import T20.Chamber.Bucket1Q12
import T20.Chamber.Bucket1Q13
import T20.Chamber.Bucket1Q14
import T20.Chamber.Bucket1Q15
import T20.Chamber.Bucket1Q16
import T20.Chamber.Bucket1Q17
import T20.Chamber.Bucket1Q18
import T20.Chamber.Bucket1Q19
import T20.Chamber.Bucket1Q20
import T20.Chamber.Bucket1Q21
import T20.Chamber.Bucket1Q22
import T20.Chamber.Bucket1Q23
import T20.Chamber.Bucket1Q24
import T20.Chamber.Bucket1Q25
import T20.Chamber.Bucket1Q26
import T20.Chamber.Bucket1Q27
import T20.Chamber.Bucket1Q28
import T20.Chamber.Bucket1Q29
import T20.Chamber.Moments1

namespace T20.Chamber.Price.Source1
open T20.Chamber.Sums Tri
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

theorem checkedTriples : Triples 1 book1 data edges := by
  have hb : routed.Valid data := bankOK
  apply Tri.sound range1 hb geometric Tri.edges1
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
end T20.Chamber.Price.Source1
