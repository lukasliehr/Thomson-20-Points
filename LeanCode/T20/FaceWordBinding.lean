import T20.FaceQueueReal
import T20.FaceTileFactors
namespace T20.FaceWordBinding
open Routing
def readBits (v off len : Nat) := v >>> off &&& ((1 <<< len)-1)
theorem bit (v off len i : Nat) : (readBits v off len).testBit i = (decide (i<len) && v.testBit (off+i)) := by
  simp only [readBits,Nat.testBit_and,Nat.testBit_shiftRight,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_comm]
theorem nested (v a n b m : Nat) (bound : b+m≤n) :
    readBits (readBits v a n) b m = readBits v (a+b) m := by
  apply Nat.eq_of_testBit_eq;intro i
  rw [bit,bit,bit]
  by_cases small : i<m
  · have h : b+i<n := by omega
    simp [small,h,Nat.add_assoc]
  · simp [small]
theorem shifted (v a n b m : Nat) (bound : b+m≤n) :
    readBits ((readBits v a n) >>> b) 0 m = readBits v (a+b) m := by
  simpa only [readBits,Nat.shiftRight_zero] using nested v a n b m bound

theorem pair_raw (v off len d j : Nat) (bound : (d+2)*(j+1)≤8*len) :
    Pair.rawField (bytes v off len) (d+1) j =
      (readBits v (8*off+(d+2)*j) (d+2):ℤ) - (2:ℤ)^(d+1) := by
  change (readBits (readBits v (8*off) (8*len)) ((d+2)*j) (d+2):ℤ)-_ = _
  rw [nested v _ _ _ _ (by simpa only [Nat.mul_succ] using bound)]

def priceFactors (b : Block) (p : FaceQueue.Page) (i : Nat) :=
  bytes b.faceData (FaceQueue.originalOffset b p i+3) ((500*(FaceQueue.originalDegree b p i+2)+7)/8)
theorem limit (j n d : Nat) (hj : j<n) : (d+2)*(j+1)≤8*((n*(d+2)+7)/8) := by
  calc
    _ ≤ (d+2)*n := Nat.mul_le_mul_left _ hj
    _ = n*(d+2) := Nat.mul_comm _ _
    _ ≤ _ := by omega
theorem raw_agree {b : Block} {p : FaceQueue.Page} {i j : Nat} (hj : j<500) :
    let d := FaceQueue.originalDegree b p i
    Pair.rawField (priceFactors b p i) (d+1) j = Pair.rawField (FaceQueue.originalFactors b p i) (d+1) j := by
  dsimp only
  unfold priceFactors FaceQueue.originalFactors
  rw [pair_raw _ _ _ _ _ (limit _ _ _ hj),pair_raw _ _ _ _ _ (limit _ 520 _ (by omega))]
theorem scaled_agree {b : Block} {p : FaceQueue.Page} {i j : Nat} (hj : j<500) :
    let d := FaceQueue.originalDegree b p i
    FaceQueue.trueX (priceFactors b p i) d j=FaceQueue.trueX (FaceQueue.originalFactors b p i) d j := by
  dsimp only
  unfold FaceQueue.trueX FaceQueue.sig FaceQueue.limb
  have h := raw_agree (b:=b) (p:=p) (i:=i) hj
  unfold Pair.rawField at h; rw [Int.sub_left_inj] at h
  simpa only [Nat.add_assoc] using congrArg (fun v : ℤ => (v-2^((FaceQueue.originalDegree b p i+2)-1))*
    (((1:Nat) <<< (21-FaceQueue.originalDegree b p i)):ℤ)) h
#print axioms scaled_agree
end T20.FaceWordBinding
