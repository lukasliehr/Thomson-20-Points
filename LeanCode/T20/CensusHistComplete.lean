import T20.HistBack7
import T20.HistBack8
import T20.HistBack9
import T20.HistBack10
import T20.HistBack11
import T20.HistBack12
import T20.HistBack13
import T20.HistBack14
import T20.HistBack15
import T20.HistBack16
import T20.HistBack17
import T20.HistBack18
import T20.HistBack19
import T20.HistBack20
import T20.CensusHistFinal
namespace T20.Hull20.Census
theorem coveredParents {n k : Nat} (lo : 6 ≤ n) (hi : n < 20)
    (hk : histAllowed (n+1) k = true) : backTest (n+1) (histAllowed n) k = true := by
  interval_cases n
  · exact HistSet.sound layer7Back hk
  · exact HistSet.sound layer8Back hk
  · exact HistSet.sound layer9Back hk
  · exact HistSet.sound layer10Back hk
  · exact HistSet.sound layer11Back hk
  · exact HistSet.sound layer12Back hk
  · exact HistSet.sound layer13Back hk
  · exact HistSet.sound layer14Back hk
  · exact HistSet.sound layer15Back hk
  · exact HistSet.sound layer16Back hk
  · exact HistSet.sound layer17Back hk
  · exact HistSet.sound layer18Back hk
  · exact HistSet.sound layer19Back hk
  · exact HistSet.sound layer20Back hk

theorem merge_allowed {G : AdjTable} {u v a b : Vertex} (h : Contractible G u v a b)
    (m : Mesh G) {n : Nat} (lo : 6 ≤ n) (hi : n < 20) (size : (support G).card = n+1)
    (keep : histAllowed (n+1) (histogram G) = true) : histAllowed n (histogram (merge G u v)) = true :=
  reduction_allowed h m (by omega) size (coveredParents lo hi keep)

#print axioms merge_allowed
#print axioms final_allowed
end T20.Hull20.Census
