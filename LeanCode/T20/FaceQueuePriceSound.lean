import T20.FaceQueuePrices
import T20.FaceNonedgePhysical
import T20.PairUnitSound
namespace T20.FaceQueue.Prices
open Routing Finset
noncomputable section
def W (u d p : Nat) : Fin 7 → ℤ :=
  let g := grad u d (Pair.firstLabel p) (Pair.secondLabel p)
  Pair.weights (4*g 9 0) (4*g 3 9) (4*g 4 12) (4*g 3 16) (4*g 2 19) (4*g 4 21)
def correction (u d p : Nat) :=
  let g := grad u d (Pair.firstLabel p) (Pair.secondLabel p)
  Pair.correction (4*g 9 0) (4*g 3 9) (4*g 4 12) (4*g 3 16) (4*g 2 19) (4*g 4 21)
def target (w p : Nat) := 4*(262144*signed64 (bytes w (8*(2+p)) 8)+12*2^26)
private theorem frcE {α} (z : Nat) (k : Nat → α) : CAP.frcN z k = k z := rfl
private theorem selectCol (s : Fin 12) (l : Fin 7) : Pair.selected cols s.val l = FaceNonedge.col s l :=
  (FaceNonedge.same_depth_five s l).symm

theorem checked_row (m u d w p : Nat) (s : Fin 12)
    (hs : Pair.slot m (Pair.firstLabel p) (Pair.secondLabel p) = s.val) (hn : s.val ≠ 0)
    (ok : checkPair m u d w p = true) (j : Fin 448) :
    target w p ≤ (∑ l, W u d p l*FaceNonedge.entry s j l) + correction u d p := by
  let g := grad u d (Pair.firstLabel p) (Pair.secondLabel p)
  simp only [checkPair,frcE,quickSlot_eq,hs,if_neg hn,Pair.forceInt_eq,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  have bd : |target w p| ≤ (2:ℤ)^63 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast ok.2.1
  have b := Pair.sixMask_lower 448 s.val cols (target w p) (4*g 9 0) (4*g 3 9) (4*g 4 12) (4*g 3 16) (4*g 2 19) (4*g 4 21)
    (fun l => by rw [selectCol]; exact FaceNonedge.widths s l) bd ok.2.2 j j.isLt
  change target w p ≤ Pair.linearValue (Pair.selected cols s.val) (W u d p) (correction u d p) j at b
  refine b.trans_eq ?_
  simp only [Pair.linearValue,selectCol,← fun l => FaceNonedge.all_bind s l j,mul_sub,sum_sub_distrib,← sum_mul]
  ring

private theorem point {F : Nat → Bool} {n lo i : Nat} (h : Pair.walkPairs F n lo = true) (hl : lo ≤ i) (hu : i < lo+n) : F i = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp h
    by_cases e : i=lo
    · simpa [e] using h.1
    · exact ih h.2 (by omega) (by omega)

theorem checked_pair (b : Block) (p : Page) (i : Nat) (h : checkNonedges b p i = true) (k : Fin 190) :
    let leaf := bytes p.address (126*i) 4
    let off := bytes p.address (126*i+4) 4-b.faceStart
    let d := bytes b.faceData (off+2) 1
    checkPair (bytes b.masks (80*(leaf-b.first)) 80) (bytes b.faceData (off+3) ((500*(d+2)+7)/8)) d
      (bytes p.book (1824*i) 1824) k = true := by
  simp only [checkNonedges,frcE] at h
  exact point h (Nat.zero_le _) k.isLt
#print axioms checked_row
end
end T20.FaceQueue.Prices
