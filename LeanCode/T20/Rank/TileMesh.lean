import T20.Rank.TileReceipt
namespace T20.Rank.Tile
open CaseGeometry Faces Routing
noncomputable section

/-- The same face order as the rank records, in the format used by the
face-route interpolation lemmas. The checks also confirm both corner orientations. -/
def pack (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldr (fun i x => s i + 256*x) 0

def mesh (g : Fin 2) : FaceGraph.Mesh where
  mask := mask g
  faces := pack (fun i =>
    let f := i/9
    let a := i%3
    if i%9<3 then Access.vertexNo g f a
    else if i%9<6 then Access.edgeNo g f a else Access.u8 sides (108*g.val+3*f+a)) 324
  ends := edgeWords g
  rankId := (List.finRange 54).foldl (fun z e =>
    z + ((e.val+1) <<< (8*(edgeRecord g e).val))) 0
  inverse := bytes inverseEdges (108*g.val) 108

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

theorem mesh_ok : ∀ g : Fin 2, FaceGraph.check (mesh g) = true := by decide +kernel

theorem labels_ok : ∀ g : Fin 2,
    (∀ e : Edge, FaceGraph.first (mesh g) e = left g e ∧ FaceGraph.lastV (mesh g) e = right g e) ∧
    (∀ f : Fin 36, ∀ a : A,
      FaceGraph.tip (mesh g) (FaceGraph.oAt f a) = third g (corner36 f a) ∧
      FaceGraph.eId (mesh g) (FaceGraph.oAt f a) = eid g (corner36 f a)) := by decide +kernel

#print axioms mesh_ok
#print axioms labels_ok
end
end T20.Rank.Tile
