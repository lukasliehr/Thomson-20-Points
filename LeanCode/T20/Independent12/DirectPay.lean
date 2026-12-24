import T20.Independent12.Exposed
namespace T20.Rank.Traverse.DirectPay
open FaceTile FacePlan Tile Bulk FaceBinning Routing FaceWide FaceWide.Algebra PriceCache Exposed
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 60000
set_option Elab.async false

def payment (m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b : ℤ) (ls : Axis → Nat) (t : Kernel.Table) (mask : Nat) :=
  Fast.m3 (fun a => Fast.goodRow (ls a)) &&
  let w := Fast.total (Fast.stripe ls 0 false) (Fast.stripe ls 1 false) (Fast.stripe ls 2 false)
    (Fast.stripe ls 0 true) (Fast.stripe ls 1 true) (Fast.stripe ls 2 true) (b*unit)
  let z := 16384*w + angles t m0 m1 m2 + lambdaSum t l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
  mask < 2^(FaceWide.Algebra.step-88) && checkWord (2^88*Kernel.bigUnit+z) (repeated mask)


private theorem one {α} (f : α → Bool) (x : α) : CAP.Enum.allList f [x] = f x := by
  change (f x && true) = f x
  rw [Bool.and_true]

theorem payment_eq (m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b : ℤ)
    (ls : Axis → Nat) (t : Kernel.Table) (mask : Nat) :
    payment m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b ls t mask =
      scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b ls t [⟨0,1,mask⟩] := by
  have h : validGroup ⟨0,1,mask⟩ = true := rfl
  simp only [payment,scalar,one,h,Bool.and_true,FaceGuarded.product_eq,
    Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]

def pass (zero : (Axis → Nat) → Kernel.Table → Nat → Bool)
    (pay : (Axis → Nat) → Kernel.Table → List FaceTile.Group → Bool)
    (W : A → Nat) (t : Tape) (w : Pointer) :=
  if h : w.stage.val < 4 then
    let d : Level := ⟨w.stage.val,h⟩
    decide (LowPos d.val w.pos) &&
      (t.inactive w.start == 0 || blank t w.start d.val w.pos) &&
      (t.length w.start == 0 ||
        if t.length w.start == 1 && (t.price w.start 0).num == 0 && (t.price w.start 0).den == 1 then
          CAP.frcN (Unrolled.blow (t.price w.start 0).bits) fun mask =>
          FaceSparse.Sliced.cache3 (cut W w.stage w.pos) fun lines =>
            zero lines (table d w.pos) mask
        else
          Unrolled.packGroups (t.groups w.start) fun gs =>
          FaceSparse.Sliced.cache3 (cut W w.stage w.pos) fun lines =>
            pay lines (table d w.pos) gs)
  else true

def work (F : Face) (W : A → Nat) (v : Tape) :=
  forced F fun m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b =>
    guard m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b &&
      FaceSparse.Sliced.cache3 W fun z =>
        CAP.Enum.allBelow (fun j => atPointer (v.pointer j)
          (pass (payment m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) (scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) z v)) v.size

def inspect (r : R) (f : Fin 36) (t : Tape) :=
  lockTape t (work (template r f) (Bulk.lineWord r f))
def batch (r : R) (s : Fin 36 → Tape) := FaceEnum.all fun f => inspect r f (s f)


private theorem force {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

theorem pass_eq (m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b : ℤ) (W : A → Nat) (t : Tape) :
    pass (payment m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) (scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) W t = cost (scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) W t := by
  funext w
  unfold pass cost
  by_cases quick : (t.length w.start == 1 && (t.price w.start 0).num == 0 && (t.price w.start 0).den == 1) = true
  · have h := quick
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨count,num⟩,den⟩ := h
    have onePrice : t.groups w.start = [t.price w.start 0] := by
      rw [Tape.groups,count]
      rfl
    simp only [if_pos quick]
    simp only [onePrice,Unrolled.packGroups,force,num,den,payment_eq,FaceSparse.Sliced.cache3]
  · simp only [if_neg quick]

theorem work_eq (F : Face) (W : A → Nat)  : work F W = combined F W := by
  funext v
  simp only [work,combined,pass_eq]

theorem verified {r s} (ok : batch r s = true) : smallSheet r s := by
  apply Exposed.verified
  simpa only [batch,Exposed.batch,inspect,Exposed.inspect,work_eq] using ok

#print axioms verified

end
end T20.Rank.Traverse.DirectPay
