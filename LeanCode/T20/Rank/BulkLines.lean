import T20.Rank.BulkLinesCore
import T20.Rank.BulkLinesData

namespace T20.Rank.Bulk
open CaseGeometry Tile Faces Routing
noncomputable section

def lineWord (r : Tile.R) (f : Fin 36) (a : Tile.A) :=
  CAP.slot (128 * usedWidth r) (Words.record r.val) (occurrence r f a)

def rankLines (r : Tile.R) (f : Fin 36) (l : Tile.Scale) : GridLines :=
  fun a i => FaceBanks.Sliced.field
    (Block.row (lineWord r f a) (Block.pickPart l i)) (i%64)
end
end T20.Rank.Bulk
