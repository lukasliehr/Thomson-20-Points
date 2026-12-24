import T20.FaceProjection
namespace T20.FaceMask
open Finset
noncomputable section
def selected (mask j : Nat) := mask.testBit (80*j)
def passed (v : Int) (mask : Nat) : Bool := 0 ≤ v && (v.toNat >>> 70) &&& mask == mask

theorem bit (v : Int) (s j : Nat) (hp : passed v s = true) (hs : selected s j = true) :
    2^70 ≤ CAP.slot 80 v.toNat j := by
  have h : (v.toNat >>> 70) &&& s = s := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).2
  have w := congrArg (fun z : Nat => z.testBit (80*j)) h
  change s.testBit (80*j)=true at hs
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,hs,Bool.and_true] at w
  have on : (CAP.slot 80 v.toNat j).testBit 70 = true := by
    rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    norm_num at *; simpa only [Nat.add_comm] using w
  exact le_of_not_gt (fun h => by rw [Nat.testBit_lt_two_pow h] at on; contradiction)

theorem selected_lower {m n : Nat} (col : Fin m → Nat) (w : Fin m → Int) (s j : Nat) (hj : j<n)
    (width : ∀ k,col k<2^(80*n)) (bounded : ∀ t<n, |FaceProjection.row col w t| ≤ 2^69)
    (hp : passed (FaceProjection.packed n col w) s = true) (hs : selected s j = true) :
    0 ≤ FaceProjection.row col w j := by
  have p : 0 ≤ FaceProjection.packed n col w := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have e := FaceProjection.proj col w _ width bounded (Int.toNat_of_nonneg p).symm j hj
  have h := bit _ _ _ hp hs
  unfold FaceProjection.val at e
  omega
end
end T20.FaceMask
