import T20.Rank.MaskJoin
import T20.Rank.BulkLinesVerified0000
import T20.Rank.BulkLinesVerified0008
import T20.Rank.BulkLinesVerified0016
import T20.Rank.BulkLinesVerified0024
import T20.Rank.BulkLinesVerified0040
import T20.Rank.BulkLinesVerified0064
import T20.Rank.BulkLinesVerified0096
import T20.Rank.BulkLinesVerified0112
import T20.Rank.BulkLinesVerified0144
import T20.Rank.BulkLinesVerified0160
import T20.Rank.BulkLinesVerified0192
import T20.Rank.BulkLinesVerified0224
import T20.Rank.BulkLinesVerified0256
import T20.Rank.BulkLinesVerified0264
import T20.Rank.BulkLinesVerified0296
import T20.Rank.BulkLinesVerified0328
import T20.Rank.BulkLinesVerified0336
import T20.Rank.BulkLinesVerified0368
import T20.Rank.BulkLinesVerified0400
import T20.Rank.BulkLinesVerified0432
import T20.Rank.BulkLinesVerified0448
import T20.Rank.BulkLinesVerified0480
import T20.Rank.BulkLinesVerified0512
import T20.Rank.BulkLinesVerified0544
import T20.Rank.BulkLinesVerified0576
import T20.Rank.BulkLinesVerified0608
import T20.Rank.BulkLinesVerified0640
import T20.Rank.BulkLinesVerified0672
import T20.Rank.BulkLinesVerified0704
import T20.Rank.BulkLinesVerified0736
import T20.Rank.BulkLinesVerified0768
import T20.Rank.BulkLinesVerified0800
import T20.Rank.BulkLinesVerified0832
import T20.Rank.BulkLinesVerified0864
import T20.Rank.BulkLinesVerified0896
import T20.Rank.BulkLinesVerified0928
import T20.Rank.BulkLinesVerified0960
import T20.Rank.BulkLinesVerified0992
import T20.Rank.BulkLinesVerified1024
import T20.Rank.BulkLinesVerified1056
import T20.Rank.BulkLinesVerified1088
import T20.Rank.BulkLinesVerified1120
import T20.Rank.BulkLinesVerified1152

namespace T20.Rank.Bulk
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem prefix1169 : Covers 0 1169 :=
  (Covers.join (Covers.join (Covers.join (Covers.join (Covers.join linesAt0 linesAt8) (Covers.join linesAt16 (Covers.join linesAt24 linesAt40))) (Covers.join (Covers.join linesAt64 linesAt96) (Covers.join linesAt112 (Covers.join linesAt144 linesAt160)))) (Covers.join (Covers.join (Covers.join linesAt192 linesAt224) (Covers.join linesAt256 (Covers.join linesAt264 linesAt296))) (Covers.join (Covers.join linesAt328 (Covers.join linesAt336 linesAt368)) (Covers.join linesAt400 (Covers.join linesAt432 linesAt448))))) (Covers.join (Covers.join (Covers.join (Covers.join linesAt480 linesAt512) (Covers.join linesAt544 (Covers.join linesAt576 linesAt608))) (Covers.join (Covers.join linesAt640 (Covers.join linesAt672 linesAt704)) (Covers.join linesAt736 (Covers.join linesAt768 linesAt800)))) (Covers.join (Covers.join (Covers.join linesAt832 linesAt864) (Covers.join linesAt896 (Covers.join linesAt928 linesAt960))) (Covers.join (Covers.join linesAt992 (Covers.join linesAt1024 linesAt1056)) (Covers.join linesAt1088 (Covers.join linesAt1120 linesAt1152))))))

theorem rankLines_ok (r : Tile.R) (f : Fin 36) (l : Tile.Scale) (i : Tile.Index)
    (_ok : Tile.binSet r f i) (hl : l.val ≤ lineDepth r) (a : Tile.A) :
    Tile.checkLine (Tile.knotOf l i a) (Tile.coefficients r f a)
      (endpoints l (rankLines r f l) i a) = true :=
  prefix1169 r (Nat.zero_le _) r.isLt f l i hl a

#print axioms prefix1169
#print axioms rankLines_ok
theorem rankLines_controls : T20.Rank.Traverse.controls := rankLines_ok
#print axioms rankLines_controls
end T20.Rank.Bulk
