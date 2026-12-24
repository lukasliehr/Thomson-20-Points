import T20.Quick.Table
import T20.Independent12.DirectPay
namespace T20.Quick
open T20.FaceTile T20.FacePlan T20.FaceBinning T20.FaceWide T20.Rank T20.Rank.Tile T20.Rank.Bulk T20.Rank.Traverse
open T20.Rank.Traverse.PriceCache T20.Rank.Traverse.Exposed
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option Elab.async false

/-- `DirectPay.pass` with the geometry table selected by binary search and passed on as a constant. -/
def pass (zero : (Axis → Nat) → Kernel.Table → Nat → Bool)
    (pay : (Axis → Nat) → Kernel.Table → List FaceTile.Group → Bool)
    (W : A → Nat) (t : Tape) (w : Pointer) : Bool :=
  if w.stage.val < 4 then
      decide (LowPos w.stage.val w.pos) &&
      (t.inactive w.start == 0 || blank t w.start w.stage.val w.pos) &&
      (t.length w.start == 0 ||
        if t.length w.start == 1 && (t.price w.start 0).num == 0 && (t.price w.start 0).den == 1 then
          CAP.frcN (Unrolled.blow (t.price w.start 0).bits) fun mask =>
          FaceSparse.Sliced.cache3 (cut W w.stage w.pos) fun lines =>
            withTable w.stage.val w.pos.x w.pos.y w.pos.z fun tb => zero lines tb mask
        else
          Unrolled.packGroups (t.groups w.start) fun gs =>
          FaceSparse.Sliced.cache3 (cut W w.stage w.pos) fun lines =>
            withTable w.stage.val w.pos.x w.pos.y w.pos.z fun tb => pay lines tb gs)
  else true

theorem pass_eq (zero pay W t) : pass zero pay W t = DirectPay.pass zero pay W t := by
  funext w
  unfold pass DirectPay.pass
  by_cases h : w.stage.val < 4
  · rw [if_pos h,dif_pos h]
    dsimp only
    by_cases lp : LowPos w.stage.val w.pos
    · simp only [fun k : Kernel.Table → Bool => withTable_eq (⟨w.stage.val,h⟩ : Level) w.pos lp k]
    · simp only [lp,decide_false,Bool.false_and]
  · rw [if_neg h,dif_neg h]

def work (F : Face) (W : A → Nat) (v : Tape) :=
  forced F fun m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b =>
    guard m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b &&
      FaceSparse.Sliced.cache3 W fun z =>
        CAP.Enum.allBelow (fun j => atPointer (v.pointer j)
          (pass (DirectPay.payment m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) (scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) z v)) v.size

theorem work_eq (F : Face) (W : A → Nat) : work F W = DirectPay.work F W := by
  funext v
  simp only [work,DirectPay.work,pass_eq]

def inspect (r : Tile.R) (f : Fin 36) (t : Tape) := lockTape t (work (template r f) (Bulk.lineWord r f))

/-- `n` consecutive faces, starting at face `n*k`. -/
def block (n : Nat) (r : Tile.R) (s : Fin 36 → Tape) (k : Nat) :=
  CAP.Enum.allBelow (fun j => let f := Fin.ofNat 36 (j + n*k); inspect r f (s f)) n

theorem gather {n m : Nat} (size : n*m = 36) {r : Tile.R} {s : Fin 36 → Tape}
    (h : ∀ k, k < m → block n r s k = true) : smallSheet r s := by
  intro f
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hk : f.val/n < m := Nat.div_lt_of_lt_mul (by rw [size]; exact f.isLt)
  have ok := (CAP.Enum.allBelow_iff _ _).mp (h (f.val/n) hk) (f.val%n) (Nat.mod_lt _ pos)
  have own : Fin.ofNat 36 (f.val%n + n*(f.val/n)) = f := by
    rw [Nat.mod_add_div]
    exact Fin.ext (Nat.mod_eq_of_lt f.isLt)
  dsimp only at ok
  rw [own,inspect,work_eq] at ok
  apply Exposed.inspect_ok (r:=r) (f:=f) (t:=s f)
  rw [Exposed.inspect,← DirectPay.work_eq]
  exact ok

theorem whole {r : Tile.R} {s : Fin 36 → Tape} (h : block 36 r s 0 = true) : smallSheet r s :=
  gather (n:=36) (m:=1) rfl fun k hk => by obtain rfl : k = 0 := by omega
                                           exact h
theorem halves {r : Tile.R} {s : Fin 36 → Tape} (a : block 18 r s 0 = true) (b : block 18 r s 1 = true) :
    smallSheet r s :=
  gather (n:=18) (m:=2) rfl fun k hk => by
    interval_cases k
    · exact a
    · exact b
#print axioms whole
#print axioms halves
end
end T20.Quick
