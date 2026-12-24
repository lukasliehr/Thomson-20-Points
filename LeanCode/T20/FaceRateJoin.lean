import T20.FaceRateShape
import T20.FaceQueuePrices
namespace T20.FaceRate
structure Family where
  book : FaceQueue.Batch
  pages : List Page
def Good (p : Page) := ∀ j : Fin p.original.size, checkPart p (36*j.val) 36 = true
def Checked (b : Family) := b.pages.map Page.original = b.book.pages ∧ ∀ p ∈ b.pages, Good p
def CheckedList (ls : List Family) := ∀ b ∈ ls, Checked b
theorem pageNil : ∀ p ∈ ([] : List Page), Good p := by simp
theorem pageCons {q l} (hh : Good q) (ht : ∀ p∈l, Good p) : ∀ p∈q::l,Good p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|m
  · exact hh
  · exact ht _ m
theorem familyNil : CheckedList [] := by simp [CheckedList]
theorem familyCons {q l} (hh : Checked q) (ht : CheckedList l) : CheckedList (q::l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|m
  · exact hh
  · exact ht _ m
theorem familyAppend {a b} (ha : CheckedList a) (hb : CheckedList b) : CheckedList (a++b) := by
  intro x hx; exact (List.mem_append.mp hx).elim (ha _) (hb _)
theorem one (p : Page) (h : Good p) (j : Fin p.original.size) (f : Fin 36) : check p (36*j.val+f.val) = true :=
  List.all_eq_true.mp (h j) f.val (List.mem_range.mpr f.isLt)
end T20.FaceRate
