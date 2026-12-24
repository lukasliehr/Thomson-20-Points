import T20.RoutingPart00
import T20.RoutingPart01
import T20.RoutingPart02
import T20.RoutingPart03
import T20.RoutingPart04
import T20.RoutingPart05
import T20.RoutingPart06
import T20.RoutingPart07
import T20.RoutingPart08
import T20.RoutingPart09
import T20.RoutingPart10
import T20.RoutingPart11
import T20.RoutingPart12
import T20.RoutingPart13
import T20.RoutingPart14
import T20.RoutingPart15
import T20.RoutingPart16
import T20.RoutingPart17
import T20.RoutingPart18
import T20.RoutingPart19
import T20.RoutingPart20
import T20.RoutingPart21
import T20.RoutingPart22
import T20.RoutingPart23
import T20.RoutingPart24
import T20.RoutingPart25
import T20.RoutingPart26
import T20.RoutingPart27
import T20.RoutingPart28
import T20.RoutingPart29
import T20.RoutingPart30
import T20.RoutingPart31
import T20.RoutingPart32
namespace T20.Routing
set_option maxRecDepth 200000
noncomputable def archive : List Block := group0 ++ (group1 ++ (group2 ++ (group3 ++ (group4 ++ (group5 ++ (group6 ++ (group7 ++ (group8 ++ (group9 ++ (group10 ++ (group11 ++ (group12 ++ (group13 ++ (group14 ++ (group15 ++ (group16 ++ (group17 ++ (group18 ++ (group19 ++ (group20 ++ (group21 ++ (group22 ++ (group23 ++ (group24 ++ (group25 ++ (group26 ++ (group27 ++ (group28 ++ (group29 ++ (group30 ++ (group31 ++ (group32))))))))))))))))))))))))))))))))
/-- Full graph-key and route agreement, all cuts and leaves consumed, and both binary streams exhausted. -/
theorem complete : Replay terminals ⟨0, 0, 0, 0, 0, 0, 0⟩ archive ⟨33493, 24420, 9067, 12199, 6, 20200477, 19428610⟩ :=
  Replay.append group0_checked (Replay.append group1_checked (Replay.append group2_checked (Replay.append group3_checked (Replay.append group4_checked (Replay.append group5_checked (Replay.append group6_checked (Replay.append group7_checked (Replay.append group8_checked (Replay.append group9_checked (Replay.append group10_checked (Replay.append group11_checked (Replay.append group12_checked (Replay.append group13_checked (Replay.append group14_checked (Replay.append group15_checked (Replay.append group16_checked (Replay.append group17_checked (Replay.append group18_checked (Replay.append group19_checked (Replay.append group20_checked (Replay.append group21_checked (Replay.append group22_checked (Replay.append group23_checked (Replay.append group24_checked (Replay.append group25_checked (Replay.append group26_checked (Replay.append group27_checked (Replay.append group28_checked (Replay.append group29_checked (Replay.append group30_checked (Replay.append group31_checked (group32_checked))))))))))))))))))))))))))))))))
#print axioms complete
end T20.Routing
