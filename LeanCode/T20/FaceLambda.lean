import CAP.Enum.Kernel
import T20.FaceQueueFactors
namespace T20.FaceLambda
open Routing
noncomputable section
def test (b : Block) (p : FaceQueue.Page) (i : Nat) : Bool :=
  let off := bytes p.address (126*i+4) 4-b.faceStart
  let code := bytes b.faceData (off+1) 1
  let w := bytes b.faceData (off+2) 1+2
  code<4 || CAP.Enum.allHigh w 216 ((bytes b.faceData (off+3) ((952*w+7)/8)) >>> (736*w))
def Book (b : FaceQueue.Batch) := ∀ p∈b.pages,∀ i : Fin p.size,test b.block p i=true
def All (xs : List FaceQueue.Batch) := ∀ b∈xs,Book b
theorem nil (b : Block) : ∀ p∈([]:List FaceQueue.Page),∀ i : Fin p.size,test b p i=true := by simp
theorem page {b : Block} {p : FaceQueue.Page} {ps : List FaceQueue.Page} (h : ∀ i : Fin p.size,test b p i=true)
    (t : ∀ q∈ps,∀ i : Fin q.size,test b q i=true) : ∀ q∈p::ps,∀ i : Fin q.size,test b q i=true := by
  intro q m;rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact t q m
theorem noBooks : All [] := by simp [All]
theorem next {b bs} (h : Book b) (t : All bs) : All (b::bs) := by
  intro q m; rcases List.mem_cons.mp m with rfl|m
  · exact h
  · exact t q m
theorem append {a b} (h : All a) (k : All b) : All (a++b) := by
  intro q m;exact (List.mem_append.mp m).elim (h _) (k _)
end
end T20.FaceLambda
