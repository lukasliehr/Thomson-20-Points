import T20.Leaf00001TileInput
import T20.FaceTileFactors
import T20.FaceQueueReport00
namespace T20.FaceTile.Leaf00001
set_option maxRecDepth 60000
set_option maxHeartbeats 0
noncomputable def seed : Seed := ⟨Routing.bytes Routing.block000.masks 80 80,graph,grid,Routing.bytes Routing.block000.faceData 1559 1549,cells,angles,factors,lines⟩
theorem bound_book : book = Routing.bytes FaceQueue.b000_0 1824 1824 ∧ Routing.bytes FaceQueue.a000_0 130 4=off ∧ Routing.bytes FaceQueue.a000_0 126 4=graph ∧ Routing.bytes FaceQueue.a000_0 142 1=grid ∧ seedDegree seed=degree ∧ grid=8 <<< (seedCode seed % 4) := by decide +kernel
theorem graph_ok : incidence seed := by unfold incidence; decide +kernel
theorem actual_factors : ∀ f, matchesFactors seed f := by unfold matchesFactors; decide +kernel
end T20.FaceTile.Leaf00001
