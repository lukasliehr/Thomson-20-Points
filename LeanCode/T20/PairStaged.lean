import T20.PairBook
import T20.PairRuns
namespace T20.Pair
open T20.Routing

noncomputable def inputAt (b : Book) (i : Nat) : GraphInput :=
  let a := b.entry
  let p := pos a.pairOffsets i
  let q := pos a.pairOffsets (i+1)
  let header := bytes a.block.pairData p 1
  ⟨bytes a.block.masks (80*i) 80, header%16, header/16, bytes a.block.pairData (p+1) (q-p-1), packedFee b i⟩

def framing (x : GraphInput) : Bool :=
  2 ≤ x.depth && x.depth ≤ 6 && 8 ≤ x.width && x.width ≤ 15 &&
  x.payload < (1 <<< (500*(1+x.width))) && x.fees < (1 <<< (190*64))

noncomputable def paid (x : GraphInput) (cols : Array Nat) (k : Nat) : Bool :=
  let i := firstLabel k
  let j := secondLabel k
  let s := slot x.mask i j
  s<12 && pairUnit x.payload x.width i j (14*(1 <<< x.depth)) cols s ((bytes x.fees (8*k) 8:Int)-2^63)

private theorem atWalk (pred : Nat → Bool) (n lo : Nat) (h : walkPairs pred n lo = true) :
    ∀ i, lo ≤ i → i<lo+n → pred i = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    intro i hl hu
    have cs := Bool.and_eq_true_iff.mp h
    by_cases he : i=lo
    · simpa [he] using cs.1
    · exact ih (lo+1) cs.2 i (by omega) (by omega)

noncomputable def rowTest (t : Nat → Array Nat) (b : Book) (i : Nat) : Bool :=
  if bytes b.entry.block.routes i 1 != 0 then true else
    let x := inputAt b i
    framing x && (totalOK x && pairRuns x (t x.depth) 0 190)

def RowClaim (t : Nat → Array Nat) (b : Book) (i : Nat) : Prop :=
  bytes b.entry.block.routes i 1 = 0 →
  let x := inputAt b i
  framing x = true ∧ totalOK x = true ∧ ∀ k < 190, paid x (t x.depth) k = true

theorem rowSound {t b i} (ok : rowTest t b i = true) : RowClaim t b i := by
  intro hp
  simp only [rowTest,hp,bne_self_eq_false, Bool.false_eq_true, if_false] at ok
  have h := Bool.and_eq_true_iff.mp ok
  have g := Bool.and_eq_true_iff.mp h.2
  refine ⟨h.1,g.1,?_⟩
  intro k hk
  exact atWalk (paid (inputAt b i) (t (inputAt b i).depth)) 190 0 g.2 k (Nat.zero_le _) hk

def BookClaim (t : Nat → Array Nat) (b : Book) : Prop := ∀ i < b.entry.block.size, RowClaim t b i

theorem blockSound {t b} (h : walkPairs (rowTest t b) b.entry.block.size 0 = true) : BookClaim t b :=
  fun i hi => rowSound (atWalk _ _ _ h i (Nat.zero_le _) (by simpa using hi))

theorem walkNext {pred : Nat → Bool} {n lo} (h : pred lo = true) (ht : walkPairs pred n (lo+1) = true) :
    walkPairs pred (n+1) lo = true := Bool.and_eq_true_iff.mpr ⟨h,ht⟩

def AllBooks (t : Nat → Array Nat) (xs : List Book) : Prop := ∀ b ∈ xs, BookClaim t b

theorem consPaid {t b xs} (h : BookClaim t b) (hs : AllBooks t xs) : AllBooks t (b::xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hm
  · exact h
  · exact hs _ hm

theorem noBooks (t) : AllBooks t [] := by simp [AllBooks]
end T20.Pair
