import T20.FaceRateJoin
import T20.FaceRatePath
import T20.FaceTreeCoverage
import T20.FaceQueueAssignments
namespace T20.FaceRate
open Routing
noncomputable section
def begin (p : Page) (j : Nat) := bytes p.ix (4*j) 4
def record (p : Page) (j : Nat) := bytes p.data (begin p j) (begin p (j+1)-begin p j)
private theorem forceEq {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl

theorem atRecord (p : Page) (h : Good p) (i : Fin p.original.size) (f : Fin 36) :
    let k := 36*i.val+f.val
    let n := bytes p.original.address (126*(k/36)+16) 1
    recOK n (begin p (k+1)-begin p k) (record p k)=true := by
  have chk := one p h i f
  simp only [check,forceEq,Bool.and_eq_true_iff] at chk
  exact chk.2

private theorem get_page (addr : Nat) (ps : List FaceQueue.Page) (start n j : Nat)
    (ok : FaceQueue.consecutive addr start ps n) (lo : start≤j) (hi : j<n) :
    ∃ p∈ps, ∃ i : Fin p.size, p.first+i.val=j := by
  induction ps generalizing start with
  | nil => change start=n at ok; omega
  | cons p ps ih =>
    obtain ⟨offset,_,_,rest⟩ := ok
    by_cases inside : j<start+p.size
    · exact ⟨p,by simp,⟨j-start,by omega⟩,by dsimp; omega⟩
    · obtain ⟨q,mem,i,eq⟩ := ih _ rest (by omega)
      exact ⟨q,by simp [mem],i,eq⟩

theorem addressed_reaches (a : FaceQueue.AddressedBatch) (b : Family) (same : b.book=a.batch)
    (ag : FaceQueue.Graphs a) (book : FaceQueue.Verified a.batch) (shape : Checked b) (i : Fin a.batch.block.size)
    (route : bytes a.batch.block.routes i 1=1) (A : Fin 54 → Fin 64) (f : Fin 36) (root : Fin 512)
    (choice : Nat → Fin 8) :
    ∃ p∈b.pages, ∃ j : Fin p.original.size,
      FaceQueue.matched A (a.batch.block.first+i.val) a.batch.addresses (p.original.first+j.val) ∧
      ∃ lv k, let r := record p (36*j.val+f.val)
              Path r root choice lv k ∧ lv<4 ∧ k<sizeAt r lv ∧ 0<label r lv k ∧ label r lv k≤nr r+2 := by
  obtain ⟨ix,hi,found⟩ := FaceQueue.from_graph a ag i route A
  obtain ⟨q,hq,t,e⟩ := get_page _ _ 0 _ ix book.2 (Nat.zero_le _) hi
  have mem : q∈b.pages.map Page.original := by simpa only [shape.1,same] using hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  refine ⟨p,hp,t,e ▸ found,?_⟩
  exact reaches_terminal (atRecord p (shape.2 p hp) t f) root choice
#print axioms addressed_reaches
end
end T20.FaceRate
