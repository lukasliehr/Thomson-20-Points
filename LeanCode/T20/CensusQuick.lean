import T20.CensusPop
import T20.CensusSpan
namespace T20.PackedCensus
open T20.Hull20 CAP CAP.Enum
noncomputable section

theorem force_apply {α : Type} (x : Nat) (f : Nat → α) : frcN x f = f x := rfl
def withRing {α : Type} (w : RingData) (f : RingData → α) :=
  frcN w.degree fun d => frcN w.forward fun fw => frcN w.inverse fun iv =>
  frcN w.prefixes fun p => frcN w.replies fun r => f ⟨d,fw,iv,p,r⟩
theorem withRing_eq {α : Type} (w : RingData) (f : RingData → α) : withRing w f = f w := by cases w; rfl

def quickCut (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :=
  let arc := arcWord D.prefixes s r i
  frcN arc.1 fun moved => frcN arc.2 fun near =>
  frcN (CAP.slot 128 D.replies (tri r s)) fun w =>
  frcN (w &&& 1048575) fun j =>
    if Nat.blt j count then testCut g (dst j) i n moved near (n+1) (w >>> 20)
    else frcN (cutWord g i n moved near) fun child => !Census.histAllowed (n+1) (fastRows child 20)

theorem quickCut_eq (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :
    quickCut dst count g n i D s r = prunedCut dst count g n i D s r := by
  simp only [quickCut,prunedCut,force_apply,fastRows_eq,graphHist]

def quickRing (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :=
  Census.cycles q n (vertex i) D.ring && prefixesValid D.ring D.prefixes &&
  allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) || quickCut dst count g n i D s r) r) D.degree

theorem quickRing_eq (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :
    quickRing dst count g q n i D = prunedRing dst count g q n i D := by
  simp only [quickRing,prunedRing,prunedCuts,quickCut_eq]

def quickRow (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (readBytes w 0 24) fun q =>
    matrixLayout g q && allBelow (fun i => frcN (readBytes w (24+2*i) 2) fun off =>
      withRing (rawRing w off) fun r => quickRing dst count g q n i r) n
theorem quickRow_eq (dst : Nat → Nat) (count n g w : Nat) :
    quickRow dst count n g w = streamRow dst count n g w := by
  simp only [quickRow,force_apply,withRing_eq,quickRing_eq,streamRow,prunedRow]

def quickBlock (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  allBelow (fun j => frcN (rowAt bounds bytes j) fun row =>
    frcN (src (base+j)) fun g => quickRow dst count n g row) size

theorem Span.quick {src dst count n base size bounds bytes} (hn : n < 20)
    (ok : quickBlock src dst count n base size bounds bytes = true) :
    Span src dst n count base (base+size) :=
  Span.block hn (by simpa only [quickBlock,streamBlock,quickRow_eq] using ok)

end
end T20.PackedCensus
