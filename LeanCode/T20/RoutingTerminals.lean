import T20.RoutingCore
namespace T20.Routing
def terminal0 : Terminal := ⟨14345,34560,fileSlice% "upstream/Certificates/day/remaining.g6" 0 34,1510359106573233112812321403548442604751254226370147385423⟩
theorem terminal0_matches : terminal0.record = (fileSlice% "upstream/Certificates/sieve/remaining.g6" 1175006 34) ∧ graph6 terminal0.record = some terminal0.key := by decide +kernel
def terminal1 : Terminal := ⟨14507,34744,fileSlice% "upstream/Certificates/day/remaining.g6" 34 34,1510359107299696613213687535645909934486831108723583746107⟩
theorem terminal1_matches : terminal1.record = (fileSlice% "upstream/Certificates/sieve/remaining.g6" 1181262 34) ∧ graph6 terminal1.record = some terminal1.key ∧ terminal1.record = (fileSlice% "upstream/Certificates/day/open.g6" 0 34) ∧ terminal1.record = (fileSlice% "upstream/Certificates/edge3/w34744.bin" 0 34) ∧ terminal1.record = (fileSlice% "upstream/Certificates/move/iter34744.bin" 0 34) := by decide +kernel
def terminal2 : Terminal := ⟨21959,47496,fileSlice% "upstream/Certificates/day/remaining.g6" 68 34,1510359106573233112812321403548442673220956550757535449213⟩
theorem terminal2_matches : terminal2.record = (fileSlice% "upstream/Certificates/sieve/remaining.g6" 1614830 34) ∧ graph6 terminal2.record = some terminal2.key ∧ terminal2.record = (fileSlice% "upstream/Certificates/day/open.g6" 34 34) ∧ terminal2.record = (fileSlice% "upstream/Certificates/edge3/w47496.bin" 0 34) ∧ terminal2.record = (fileSlice% "upstream/Certificates/move/iter47496.bin" 0 34) := by decide +kernel
def terminal3 : Terminal := ⟨22994,48704,fileSlice% "upstream/Certificates/day/remaining.g6" 102 34,1510718285940665383408126801263057704258508844994975498331⟩
theorem terminal3_matches : terminal3.record = (fileSlice% "upstream/Certificates/sieve/remaining.g6" 1655902 34) ∧ graph6 terminal3.record = some terminal3.key ∧ terminal3.record = (fileSlice% "upstream/Certificates/day/open.g6" 68 34) ∧ terminal3.record = (fileSlice% "upstream/Certificates/rankend/certs/second4.bin" 0 34) := by decide +kernel
def terminal4 : Terminal := ⟨22995,48705,fileSlice% "upstream/Certificates/day/remaining.g6" 136 34,1510718378016691598836065092860219176526813324521834545211⟩
theorem terminal4_matches : terminal4.record = (fileSlice% "upstream/Certificates/sieve/remaining.g6" 1655936 34) ∧ graph6 terminal4.record = some terminal4.key ∧ terminal4.record = (fileSlice% "upstream/Certificates/day/open.g6" 102 34) ∧ terminal4.record = (fileSlice% "upstream/Certificates/rankend/certs/second5.bin" 0 34) := by decide +kernel
def terminal5 : Terminal := ⟨23026,48736,fileSlice% "upstream/Certificates/day/remaining.g6" 170 34,1510359107298274940707281167865721272265246720664604770531⟩
theorem terminal5_matches : terminal5.record = (fileSlice% "upstream/Certificates/sieve/remaining.g6" 1656990 34) ∧ graph6 terminal5.record = some terminal5.key ∧ terminal5.record = (fileSlice% "upstream/Certificates/day/open.g6" 136 34) := by decide +kernel
def terminals : List Terminal := [terminal0, terminal1, terminal2, terminal3, terminal4, terminal5]
end T20.Routing
