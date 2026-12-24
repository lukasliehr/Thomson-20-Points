import T20.FaceQueueFactors
import T20.FaceSlotFast
import T20.PairTables
import T20.PairRuns
namespace T20.FaceQueue.Prices
open Routing
noncomputable section
def cols : Array Nat := Pair.cols5
def grad (u d i j rows first : Nat) :=
  Pair.dotRows u (d+1) i j rows first * ((1:Int) <<< (2*(21-d))) / 16384
def checkPair (m u d w p : Nat) : Bool :=
  CAP.frcN (Pair.firstLabel p) fun i => CAP.frcN (Pair.secondLabel p) fun j =>
  CAP.frcN (quickSlot m i j) fun s =>
  Pair.forceInt (signed64 (bytes w (8*(2+p)) 8)) fun fee =>
  if s=0 then fee == 0 else
    s<12 && Pair.forceInt (grad u d i j 9 0) (fun a =>
      Pair.forceInt (grad u d i j 3 9) fun b =>
      Pair.forceInt (grad u d i j 4 12) fun c =>
      Pair.forceInt (grad u d i j 3 16) fun e =>
      Pair.forceInt (grad u d i j 2 19) fun f =>
      Pair.forceInt (grad u d i j 4 21) fun g =>
      let target := 4*(262144*fee+12*2^26)
      decide (target.natAbs ≤ 2^63) && Pair.sixMask 448 cols s target (4*a) (4*b) (4*c) (4*e) (4*f) (4*g))

def checkNonedges (block : Block) (p : Page) (i : Nat) : Bool :=
  let leaf := bytes p.address (126*i) 4
  let off := bytes p.address (126*i+4) 4-block.faceStart
  let d := bytes block.faceData (off+2) 1
  CAP.frcN (bytes block.masks (80*(leaf-block.first)) 80) fun m =>
  CAP.frcN (bytes block.faceData (off+3) ((500*(d+2)+7)/8)) fun u =>
  CAP.frcN d fun b =>
  CAP.frcN (bytes p.book (1824*i) 1824) fun w =>
    Pair.walkPairs (checkPair m u b w) 190 0

def Nonedges (b : Batch) := ∀ p ∈ b.pages, ∀ i : Fin p.size, checkNonedges b.block p i = true
def AllNonedges (xs : List Batch) := ∀ b ∈ xs, Nonedges b
theorem npNil (b : Block) : ∀ p ∈ ([] : List Page), ∀ i : Fin p.size, checkNonedges b p i = true := by simp
theorem npCons (b : Block) (p : Page) (ps : List Page) (hp : ∀ i : Fin p.size, checkNonedges b p i = true)
    (hs : ∀ p ∈ ps, ∀ i : Fin p.size, checkNonedges b p i = true) :
    ∀ q ∈ p::ps, ∀ i : Fin q.size, checkNonedges b q i = true := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact hp
  · exact hs _ h
theorem nextStep {pred : Nat → Bool} {n lo} (h : pred lo=true) (tail : Pair.walkPairs pred n (lo+1)=true) :
    Pair.walkPairs pred (n+1) lo = true := Bool.and_eq_true_iff.mpr ⟨h,tail⟩
private theorem getStep {pred : Nat → Bool} {n lo} (h : Pair.walkPairs pred n lo=true) (i : Nat) (hl : lo≤i) (hh : i<lo+n) : pred i = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp h
    by_cases w : i=lo
    · simpa [w] using h.1
    · exact ih h.2 (by omega) (by omega)
theorem ofSteps {pred : Nat → Bool} {n} (h : Pair.walkPairs pred n 0=true) (i : Fin n) : pred i.val=true :=
  getStep h _ (Nat.zero_le _) (by simpa using i.isLt)
theorem nilPrices : AllNonedges [] := by simp [AllNonedges]
theorem consPrices {b l} (hb : Nonedges b) (hl : AllNonedges l) : AllNonedges (b::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact hb
  · exact hl _ h
theorem appendPrices {a b} (ha : AllNonedges a) (hb : AllNonedges b) : AllNonedges (a++b) := by
  intro x hx; exact (List.mem_append.mp hx).elim (ha _) (hb _)
end
end T20.FaceQueue.Prices
