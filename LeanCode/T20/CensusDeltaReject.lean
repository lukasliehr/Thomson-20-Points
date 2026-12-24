import T20.CensusLocalHistogram
import T20.CensusLocalReject
namespace T20.PackedCensus
open T20.Hull20
noncomputable section
def compactReject (n g m near base old p : Nat) (i v a b : Vertex) :=
  if p != 0 then localReject n g m near base old p i v a b
  else if guardDelta g m near i v a b then !Census.histAllowed n (guessed base old m near i v a b)
  else localReject n g m near base old p i v a b

theorem compactReject_eq (n g m near p : Nat) (i v a b : Vertex) :
    compactReject n g m near (graphHist g) (degrees g 20) p i v a b =
    reject n (cutWord g i.val v.val m near) p := by
  unfold compactReject
  split
  · exact localReject_eq _ _ _ _ _ _ _ _ _
  · split
    · rename_i good
      rw [guessed_eq good,reject_eq]
    · exact localReject_eq _ _ _ _ _ _ _ _ _
end
end T20.PackedCensus
