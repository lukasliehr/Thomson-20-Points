import T20.FaceCertificate
namespace T20.FaceRoute
theorem checkedNil {S : Sources} {b : FaceGraph.Bank} :
    ∀ s∈([] : List FaceHybrid.Data), s.sparse.graph=b ∧ PageChecks S s := by simp
theorem checkedCons {S : Sources} {b : FaceGraph.Bank} {p : FaceHybrid.Data} {ps}
    (h : p.sparse.graph=b ∧ PageChecks S p) (k : ∀ x∈ps,x.sparse.graph=b ∧ PageChecks S x) :
    ∀ x∈p::ps,x.sparse.graph=b ∧ PageChecks S x := by
  intro q mem;rcases List.mem_cons.mp mem with rfl|e
  · exact h
  · exact k _ e
theorem partNil {S : Sources} : ∀ p∈([] : List Part),PartOK S p := by simp
theorem partCons {S : Sources} {a : Part} {ps} (h : PartOK S a) (k : ∀ p∈ps,PartOK S p) :
    ∀ p∈a::ps,PartOK S p := by intro p mem;rcases List.mem_cons.mp mem with rfl|e;exact h;exact k _ e
theorem partAppend {S : Sources} {as bs : List Part} (h : ∀ p∈as,PartOK S p) (k : ∀ p∈bs,PartOK S p) :
    ∀ p∈as++bs,PartOK S p := by intro p mem;exact (List.mem_append.mp mem).elim (h _) (k _)
theorem graph_row_member (g off : Nat) {b : FaceGraph.Bank} (eq : FaceGraph.banks[8*g+off]?=some b) : b∈FaceGraph.banks := List.mem_of_getElem? eq
end T20.FaceRoute
