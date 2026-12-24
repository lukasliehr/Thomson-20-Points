import T20.FaceTreeCoverage
import T20.FaceQueueJoin
import T20.RoutingRows
namespace T20.FaceQueue
open Routing
noncomputable section
structure AddressedBatch where
  batch : Batch
  release : Addressed
  starts : Nat
def graphReach (a : AddressedBatch) (i : Nat) := Id.run do
  let b := a.batch
  if bytes b.block.routes i 1 != 1 then return true
  let low := pos a.release.faceOffsets i
  let high := pos a.release.faceOffsets (i+1)
  let t := pos a.starts i
  let u := pos a.starts (i+1)
  return u ≤ b.count && parseTree (b.block.first+i) b.block.faceStart b.block.faceData high b.addresses
    (bytes b.block.faceData low 4) [topCuts] (low+4) t == some u

def Graphs (a : AddressedBatch) := a.release.block = a.batch.block ∧ ∀ i : Fin a.batch.block.size, graphReach a i = true
def Reachable (ls : List AddressedBatch) := ∀ a ∈ ls, Graphs a
theorem noReach : Reachable [] := by simp [Reachable]
theorem consReach {a ls} (ha : Graphs a) (hs : Reachable ls) : Reachable (a::ls) := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact ha
  · exact hs _ h
theorem appendReach {a b} (ha : Reachable a) (hb : Reachable b) : Reachable (a++b) := by
  intro x h; exact (List.mem_append.mp h).elim (ha _) (hb _)

theorem from_graph (a : AddressedBatch) (ok : Graphs a) (i : Fin a.batch.block.size)
    (face : bytes a.batch.block.routes i 1 = 1) (A : Fin 54 → Fin 64) :
    ∃ j,j < a.batch.count ∧ matched A (a.batch.block.first+i.val) a.batch.addresses j := by
  have h := ok.2 i
  simp only [graphReach,face,bne_self_eq_false,decide_eq_true_eq,Bool.and_eq_true_iff,beq_iff_eq] at h
  change (_ && _) = true at h
  obtain ⟨bound,test⟩ := Bool.and_eq_true_iff.mp h
  have lt := of_decide_eq_true bound
  obtain ⟨j,_,hj,found⟩ := tree_covers A _ _ _ _ _ _ _ _ _ (beq_iff_eq.mp test)
  exact ⟨j,hj.trans_le lt,found⟩
end
end T20.FaceQueue
