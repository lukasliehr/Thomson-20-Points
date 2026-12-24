import T20.Chamber.MoveLinesRows000
import T20.Chamber.MoveLinesRows032
import T20.Chamber.MoveLinesRows064
import T20.Chamber.MoveLinesRows096
import T20.Chamber.MoveLinesRows128
import T20.Chamber.MoveLinesRows160
import T20.Chamber.MoveLinesRows192
import T20.Chamber.MoveLinesRows224
import T20.Chamber.MoveLinesRows256
namespace T20.Chamber.Move.Local
set_option maxHeartbeats 0
set_option maxRecDepth 210000
set_option Elab.async false
open FaceBinning
theorem allRows : Covers 0 263 := (Covers.join (Covers.join (Covers.join fromRow0 fromRow32) (Covers.join fromRow64 fromRow96)) (Covers.join (Covers.join fromRow128 fromRow160) (Covers.join fromRow192 (Covers.join fromRow224 fromRow256))))

theorem lineOK (r : T20.Chamber.Move.Id) (f : Fin 36) (l : FaceBinning.Level)
    (i : T20.Chamber.Move.Tile.Index) (ok : T20.Chamber.Move.Tile.binSet r f i)
    (a : T20.Chamber.Move.Tile.A) :
    T20.Rank.Tile.checkLine (T20.Rank.Tile.knotOf l.castSucc i a)
      (T20.Chamber.Move.Tile.coefficients r f a)
      (T20.Rank.Bulk.endpoints l.castSucc (lines r f l) i a) = true :=
  by
    clear ok
    exact allRows r (Nat.zero_le _) r.isLt f l i a

#print axioms allRows
#print axioms lineOK
end T20.Chamber.Move.Local
