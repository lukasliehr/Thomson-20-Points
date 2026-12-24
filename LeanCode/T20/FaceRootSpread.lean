import T20.FaceRootSpreadData
import T20.FaceTileRun
namespace T20.FaceRoot.Spread
open T20.FaceTile
noncomputable section
def span (s : Fin 9) := 2^(8-s.val)
def highMask (s : Fin 9) := lowMask s <<< span s
def posBit (k j : Nat) :=
  let block := 2^(9-k)
  (j/block)*block*8+j%block
def expandStep (s : Fin 9) (x : Nat) := (x &&& lowMask s) ||| ((x &&& highMask s) <<< (7*span s))
def expanded (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => expandStep (Fin.ofNat 9 k) (expanded x k)
def inflate (x : Nat) := expanded x 9

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem positions : ∀ (s : Fin 9) (j : Lane),
    let old := posBit s.val j.val
    let next := posBit (s.val+1) j.val
    let shift := 7*span s
    (old=next ∧ (lowMask s).testBit next=true ∧ (next<shift ∨ (highMask s).testBit (next-shift)=false)) ∨
    (old+shift=next ∧ (lowMask s).testBit next=false ∧ (highMask s).testBit old=true) := by decide +kernel

private theorem stepBit (s : Fin 9) (j : Lane) (x : Nat) :
    (expandStep s x).testBit (posBit (s.val+1) j.val) = x.testBit (posBit s.val j.val) := by
  let shift := 7*span s
  let old := posBit s.val j.val
  let next := posBit (s.val+1) j.val
  change ((x &&& lowMask s) ||| ((x &&& highMask s) <<< shift)).testBit next = x.testBit old
  have e := positions s j
  change (old=next ∧ (lowMask s).testBit next=true ∧ (next<shift ∨ (highMask s).testBit (next-shift)=false)) ∨
    (old+shift=next ∧ (lowMask s).testBit next=false ∧ (highMask s).testBit old=true) at e
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
  rcases e with ⟨lv,lw,lt|hv⟩ | ⟨hv,lw,hw⟩
  · simp [lv,lw,not_le.mpr lt]
  · simp [lv,lw,hv]
  · rw [← hv] at lw ⊢
    simp only [lw,Bool.and_false,Bool.false_or,Nat.add_sub_cancel,hw,Bool.and_true]
    simp
theorem inflate_bit (x : Nat) (j : Lane) : (inflate x).testBit (8*j.val) = x.testBit j.val := by
  have h (k : Nat) (hk : k≤9) : (expanded x k).testBit (posBit k j.val) = x.testBit j.val := by
    induction k with
    | zero =>
      have hb : j.val < 2^(9-0) := j.isLt
      simp [expanded,posBit,Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt j.isLt,Nat.mod_eq_of_lt j.isLt]
    | succ k ih =>
      let s := Fin.ofNat 9 k
      have v : s.val=k := Nat.mod_eq_of_lt (by omega)
      have e := stepBit s j (expanded x k)
      rw [v] at e
      exact e.trans (ih (by omega))
  have e := h 9 (by decide)
  change (expanded x 9).testBit (8*j.val) = x.testBit j.val
  rw [show posBit 9 j.val = 8*j.val by change j.val/1*1*8+j.val%1=_; omega] at e
  exact e

def fast (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => CAP.frcN (fast x k) fun v => expandStep (Fin.ofNat 9 k) v
theorem fast_eq (x k : Nat) : fast x k=expanded x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change expandStep _ (fast x k)=expandStep _ (expanded x k)
    rw [ih]
theorem bits (x : Nat) (j : Lane) : (fast x 9).testBit (8*j.val)=x.testBit j.val := by
  rw [fast_eq]; exact inflate_bit x j
end
end T20.FaceRoot.Spread
