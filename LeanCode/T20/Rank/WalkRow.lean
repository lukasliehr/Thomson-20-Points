import T20.Rank.MaskComplete

namespace T20.Rank.Traverse
open Tile
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

structure PathRow where
  id : R
  page : Fin 36 → Tape
  trace : Traversed id page
end
end T20.Rank.Traverse
