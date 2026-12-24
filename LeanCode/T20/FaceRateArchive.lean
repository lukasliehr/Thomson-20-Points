import T20.FaceRateBook
import T20.FaceRateComplete
import T20.FaceQueueDomains
namespace T20.FaceRate
open Routing
noncomputable section
/-- Every global edge-bin assignment at an actual face-routed census entry reaches a
matching original signed leaf, and every chosen root and child sequence in each of its
36 face records reaches a terminal tag with a valid local label. -/
theorem every_archive_path (a : FaceQueue.AddressedBatch) (mem : a ∈ FaceQueue.locations)
    (i : Fin a.batch.block.size) (route : bytes a.batch.block.routes i 1=1) (A : Fin 54 → Fin 64)
    (f : Fin 36) (root : Fin 512) (choice : Nat → Fin 8) :
    ∃ b∈families,b.book=a.batch ∧ ∃ p∈b.pages, ∃ j : Fin p.original.size,
      FaceQueue.matched A (a.batch.block.first+i.val) a.batch.addresses (p.original.first+j.val) ∧
      ∃ lv k, let r := record p (36*j.val+f.val)
              Path r root choice lv k ∧ lv<4 ∧ k<sizeAt r lv ∧ 0<label r lv k ∧ label r lv k≤nr r+2 := by
  have ma : a.batch ∈ FaceQueue.batches := by rw [←FaceQueue.same_batches]; exact List.mem_map.mpr ⟨a,mem,rfl⟩
  have m : a.batch ∈ families.map Family.book := by simpa only [same_ledgers] using ma
  obtain ⟨b,mb,eq⟩ := List.mem_map.mp m
  exact ⟨b,mb,eq,addressed_reaches a b eq (FaceQueue.reached_archives _ mem) (FaceQueue.all_books _ ma) (all_shapes _ mb) i route A f root choice⟩
#print axioms every_archive_path
end
end T20.FaceRate
