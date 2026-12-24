import T20.FaceGraphSound
import T20.FaceQueuePrices
namespace T20.FaceGraph
def Good (b : Bank) := ∀ i : Fin b.block.size,meshAt b i=true
def Complete (l : List Bank) := ∀ b∈l,Good b
theorem nil : Complete [] := by simp [Complete]
theorem cons {b l} (h : Good b) (t : Complete l) : Complete (b::l) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl|e
  · exact h
  · exact t _ e
theorem append {a b} (h : Complete a) (k : Complete b) : Complete (a++b) := by
  intro x hx; exact (List.mem_append.mp hx).elim (h _) (k _)
theorem row_valid {b : Bank} (ok : Good b) (i : Fin b.block.size) (r : Routing.bytes b.block.routes i 1=1) : check (row b i) = true := by
  simpa only [meshAt,r,bne_self_eq_false,Bool.false_or] using ok i
end T20.FaceGraph
