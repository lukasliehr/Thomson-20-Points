import T20.RankGrid.Bank
import T20.RankSparseAngles
namespace T20.RankAngles
open GridAngle
noncomputable section
def canonicalNeed (i j k : ℕ) := (need i (min j k)).testBit (max j k)
def axisBit (flags k a : ℕ) := flags.testBit (8*k+a)
def fieldCheck (i j k word : ℕ) : Bool := canonicalNeed i j k && decide (word=canonical bank i j k)
def linkPoint (i j k row flags : ℕ) : Bool :=
  ((!axisBit flags k 0) || fieldCheck i j k (angularWord row k 0)) &&
  ((!axisBit flags k 1) || fieldCheck j k i (angularWord row k 1)) &&
  ((!axisBit flags k 2) || fieldCheck k i j (angularWord row k 2))
def linkRow (i j row flags : ℕ) : Bool := CAP.frcN flags fun f =>
  if f=0 then true else CAP.frcN row fun r => CAP.Enum.allBelow (fun k => linkPoint i j k r f) 129

theorem canonical_sound (valid : ∀ i j k : Fin 129,(need i.val j.val).testBit k.val=true →
      Bound (cutWord (bank i.val j.val) k.val) (physical 32 i.val j.val k.val))
    (i j k : Fin 129) (h : canonicalNeed i.val j.val k.val=true) :
    Bound (canonical bank i.val j.val k.val) (physical 32 i.val j.val k.val) := by
  unfold canonicalNeed at h
  unfold canonical
  rcases le_total j.val k.val with jk|kj
  · rw [min_eq_left jk,max_eq_right jk] at h ⊢
    exact valid i j k h
  · rw [min_eq_right kj,max_eq_left kj] at h ⊢
    rw [physical_swap]
    exact valid i k j h

def argument (i j k : ℕ) (a : Fin 3) :=
  if a=0 then physical 32 i j k else if a=1 then physical 32 j k i else physical 32 k i j

theorem linked_sound (valid : ∀ i j k : Fin 129,(need i.val j.val).testBit k.val=true →
      Bound (cutWord (bank i.val j.val) k.val) (physical 32 i.val j.val k.val))
    {i j k : Fin 129} {row flags : ℕ} (h : linkRow i j row flags=true) (a : Fin 3)
    (active : axisBit flags k.val a.val=true) : Bound (angularWord row k.val a.val) (argument i j k a) := by
  have nz : flags≠0 := by intro e; simp [axisBit,e] at active
  change (if flags=0 then true else CAP.Enum.allBelow (fun k => linkPoint i.val j.val k row flags) 129)=true at h
  rw [if_neg nz] at h
  have p := (CAP.Enum.allBelow_iff _ _).mp h k.val k.isLt
  obtain ⟨⟨h0,h1⟩,h2⟩ := Bool.and_eq_true_iff.mp p |>.imp_left Bool.and_eq_true_iff.mp
  have applyField (i j k : Fin 129) (w : ℕ) (hh : fieldCheck i j k w=true) : Bound w (physical 32 i j k) := by
    obtain ⟨sel,e⟩ := Bool.and_eq_true_iff.mp hh
    rw [of_decide_eq_true e];exact canonical_sound valid i j k sel
  fin_cases a
  · change axisBit flags k.val 0=true at active
    rw [active] at h0; exact applyField i j k _ h0
  · change axisBit flags k.val 1=true at active
    rw [active] at h1; exact applyField j k i _ h1
  · change axisBit flags k.val 2=true at active
    rw [active] at h2; exact applyField k i j _ h2
end
end T20.RankAngles
