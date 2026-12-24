import T20.FaceQueue
namespace T20.FaceQueue
structure Page where
  first : Nat
  size : Nat
  address : Nat
  book : Nat
structure Batch where
  block : Routing.Block
  count : Nat
  addresses : Nat
  pages : List Page

def consecutive (addr : Nat) : Nat → List Page → Nat → Prop
  | i, [], n => i = n
  | i, p::ps, n => p.first = i ∧ p.address = Routing.bytes addr (126*i) (126*p.size) ∧
      (∀ j : Fin p.size, ledger p.address p.book j = true) ∧ consecutive addr (i+p.size) ps n
def Verified (b : Batch) := routed b.block b.addresses b.count = true ∧ consecutive b.addresses 0 b.pages b.count
def AllVerified (l : List Batch) := ∀ b ∈ l, Verified b
theorem nil : AllVerified [] := by simp [AllVerified]
theorem cons {b l} (hb : Verified b) (hl : AllVerified l) : AllVerified (b::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hb
  · exact hl _ h
theorem append {a b} (ha : AllVerified a) (hb : AllVerified b) : AllVerified (a++b) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (ha _) (hb _)
end T20.FaceQueue
