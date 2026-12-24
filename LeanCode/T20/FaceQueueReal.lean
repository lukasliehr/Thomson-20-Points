import T20.FaceQueueCorrections
import T20.FaceLeaf0Real
namespace T20.FaceQueue
open Routing Finset
noncomputable section
def limb (u w mask i : Nat) := (u >>> (w*i)) &&& mask
private theorem shifted (u w mask i : Nat) : limb (u >>> w) w mask i = limb u w mask (i+1) := by
  unfold limb; rw [← Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm]
private theorem squareD (v c : Nat) :
    (((v-c+(c-v))*(v-c+(c-v)):Nat):ℤ) = ((v:Int)-(c:Int))^2 := by
  by_cases h : c≤v
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_mul,Nat.cast_sub h]; ring
  · have hv := Nat.le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hv,Nat.zero_add,Nat.cast_mul,Nat.cast_sub hv]; ring

theorem squares_eq (w centre mask n u : Nat) : (squares w centre mask n u:Int) =
    ∑ i ∈ range n,((limb u w mask i:Int)-(centre:Int))^2 := by
  induction n generalizing u with
  | zero => simp [squares]
  | succ n ih =>
    rw [squares,Nat.cast_add,ih, squareD,sum_range_succ']
    simp_rw [shifted]
    simp only [limb,Nat.mul_zero,Nat.shiftRight_zero,add_comm]

theorem angles_eq (w scale mask n u : Nat) : angle w scale mask n u =
    ∑ i ∈ range n,FaceLeaf0.angleCost (sig w (limb u w mask i)*(scale:Int)) := by
  induction n generalizing u with
  | zero => simp [angle]
  | succ n ih =>
    rw [angle,ih,sum_range_succ']
    simp_rw [shifted]
    simp only [FaceLeaf0.angleCost,limb,Nat.mul_zero,Nat.shiftRight_zero,add_comm]
    rfl

def trueX (u d : Nat) (i : Nat) := sig (d+2) (limb u (d+2) ((1 <<< (d+2))-1) i) * ((1:Nat) <<< (21-d):Nat)
def trueMu (u d : Nat) (i : Nat) := sig (d+2) (limb (u >>> (500*(d+2))) (d+2) ((1 <<< (d+2))-1) i) * ((1:Nat) <<< (26-d):Nat)
private theorem costReal (d u : Nat) :
    (-angle (d+2) (1 <<< (26-d)) ((1 <<< (d+2))-1) 20 (u >>> (500*(d+2))):ℝ) ≤
      -(∑ i ∈ range 20,(trueMu u d i:ℝ)*Real.pi*2048) := by
  rw [angles_eq,Int.cast_sum]
  exact neg_le_neg (sum_le_sum fun i _ => FaceLeaf0.angle_rounding _)

private theorem traceReal (d u : Nat) :
    let w := d+2
    let sq := squares w (1 <<< (w-1)) ((1 <<< w)-1) 500 u
    (((-((sq <<< (2*(21-d))):Int)/64 : Int):ℝ)) ≤ -(∑ i ∈ range 500,(trueX u d i:ℝ)^2)/64 := by
  let w := d+2
  let sq := squares w (1 <<< (w-1)) ((1 <<< w)-1) 500 u
  have trace : ((sq <<< (2*(21-d))):Int) = ∑ i ∈ range 500,(trueX u d i)^2 := by
    change ((sq <<< (2*(21-d)):Nat):Int) = _
    dsimp only [sq]
    rw [Nat.shiftLeft_eq,Nat.cast_mul,squares_eq,Nat.cast_pow,Nat.cast_ofNat,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [w,trueX,sig,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,one_mul,mul_pow]
    rw [show 2*(21-d)=(21-d)*2 by omega,pow_mul]
  have lo := Int.ediv_mul_le (-((sq <<< (2*(21-d))):Int)) (by decide : (64:Int)≠0)
  have rr : (-((sq <<< (2*(21-d))):Int):ℝ) = -(∑ i ∈ range 500,(trueX u d i:ℝ)^2) := by exact_mod_cast (congrArg Neg.neg trace)
  dsimp only
  change (((-((sq <<< (2*(21-d))):Int)/64 : Int):ℝ)) ≤ _
  have ev : (((-((sq <<< (2*(21-d))):Int)/64 : Int):ℝ))*64 ≤ (-((sq <<< (2*(21-d))):Int):ℝ) := by exact_mod_cast lo
  linarith only [ev,rr]
def originalOffset (b : Block) (p : Page) (i : Nat) := bytes p.address (126*i+4) 4-b.faceStart
def originalDegree (b : Block) (p : Page) (i : Nat) := bytes b.faceData (originalOffset b p i+2) 1
def originalFactors (b : Block) (p : Page) (i : Nat) :=
  bytes b.faceData (originalOffset b p i+3) ((520*(originalDegree b p i+2)+7)/8)
private theorem frcE {α} (z : Nat) (f : Nat → α) : CAP.frcN z f=f z := rfl

theorem factor_semantics {b : Block} {p : Page} {i : Nat} (ok : factorCheck b p i = true) :
    let d := originalDegree b p i
    let u := originalFactors b p i
    (signed64 (bytes p.book (1824*i) 8):ℝ) ≤ -(∑ j ∈ range 500,(trueX u d j:ℝ)^2)/64 ∧
    (signed64 (bytes p.book (1824*i+8) 8):ℝ) ≤ -(∑ j ∈ range 20,(trueMu u d j:ℝ)*Real.pi*2048) := by
  let d := originalDegree b p i
  let u := originalFactors b p i
  simp only [factorCheck,frcE,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨_,tr⟩,pi⟩ := ok
  change -(↑(squares (d+2) (1 <<< ((d+2)-1)) ((1 <<< (d+2))-1) 500 u <<< (2*(21-d))) : Int)/64 = _ at tr
  change -angle (d+2) (1 <<< (26-d)) ((1 <<< (d+2))-1) 20 (u >>> (500*(d+2))) = _ at pi
  dsimp only
  rw [← tr,← pi,Int.cast_neg]
  exact ⟨traceReal d u, costReal d u⟩

theorem every_correction (b : Batch) (hb : b∈batches) (p : Page) (hp : p∈b.pages) (i : Fin p.size) :
    let d := originalDegree b.block p i
    let u := originalFactors b.block p i
    (signed64 (bytes p.book (1824*i.val) 8):ℝ) ≤ -(∑ j ∈ range 500,(trueX u d j:ℝ)^2)/64 ∧
    (signed64 (bytes p.book (1824*i.val+8) 8):ℝ) ≤ -(∑ j ∈ range 20,(trueMu u d j:ℝ)*Real.pi*2048) :=
  factor_semantics (all_trace_angle b hb p hp i)
#print axioms every_correction
end
end T20.FaceQueue
