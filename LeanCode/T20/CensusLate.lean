import T20.CensusReject
namespace T20.PackedCensus
open T20.Hull20 CAP CAP.Enum
noncomputable section

def lateCut (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :=
  let arc := arcWord D.prefixes s r i
  frcN arc.1 fun moved => frcN arc.2 fun near =>
  frcN (CAP.slot 128 D.replies (tri r s)) fun w =>
  frcN (w &&& 1048575) fun j =>
    if Nat.blt j count then testCut g (dst j) i n moved near (n+1) (w >>> 20)
    else frcN (cutWord g i n moved near) fun child => reject (n+1) child (w >>> 20)

theorem lateCut_eq (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :
    lateCut dst count g n i D s r = quickCut dst count g n i D s r := by
  simp only [lateCut,quickCut,force_apply,reject_eq,graphHist,fastRows_eq]

def lateRing (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :=
  Census.cycles q n (vertex i) D.ring && prefixesValid D.ring D.prefixes &&
  allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) || lateCut dst count g n i D s r) r) D.degree

theorem lateRing_eq (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :
    lateRing dst count g q n i D = quickRing dst count g q n i D := by
  simp only [lateRing,quickRing,lateCut_eq]

def lateRow (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (readBytes w 0 24) fun q =>
    matrixLayout g q && allBelow (fun i => frcN (readBytes w (24+2*i) 2) fun off =>
      withRing (rawRing w off) fun r => lateRing dst count g q n i r) n
theorem lateRow_eq (dst : Nat → Nat) (count n g w : Nat) :
    lateRow dst count n g w = quickRow dst count n g w := by
  simp only [lateRow,quickRow,lateRing_eq]

def lateBlock (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  allBelow (fun j => frcN (rowAt bounds bytes j) fun row =>
    frcN (src (base+j)) fun g => lateRow dst count n g row) size

theorem Span.late {src dst count n base size bounds bytes} (hn : n < 20)
    (ok : lateBlock src dst count n base size bounds bytes = true) :
    Span src dst n count base (base+size) :=
  Span.quick hn (by simpa only [lateBlock,quickBlock,lateRow_eq] using ok)
end
end T20.PackedCensus
