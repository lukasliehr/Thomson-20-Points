import CAP.Core.PackedLemmas
import T20.RankSupportKernel
import T20.GridIntegerSupport
import CAP.Enum.ListSound
namespace T20.RankSupport
open CAP FineCells
theorem checked {n flags j raw : ℕ} {f : ℕ → ℕ → Bool} (h : run n flags j raw f=true) (k : Fin n)
    (hk : flags.testBit (8*(j*n+k.val))=true) : f k.val raw=true := by
  have bit : (slot (8*n) flags j).testBit (8*k.val)=true := by
    rw [show slot (8*n) flags j = (flags >>> (8*n*j)) &&& (2^(8*n)-1) by unfold slot;rw [mask_eq];rfl]
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show 8*k.val<8*n by omega),Bool.and_true]
    convert hk using 2 <;> ring
  simp only [run,frcN] at h
  split at h
  · rename_i z; simp [z] at bit
  · have e := (Enum.allBelow_iff _ _).mp h k.val k.isLt
    simpa only [bit,Bool.not_true,Bool.false_or] using e

theorem node_sound {flags i j row : ℕ} (h : run 129 flags j row (node i j)=true) (k : Fin 129)
    (hk : flags.testBit (8*(j*129+k.val))=true) : fastNode 32 i j k.val row := by
  exact of_decide_eq_true (checked h k hk)

theorem cell_sound {flags i j raw : ℕ} (h : run 128 flags j raw (cell i j)=true) (k : Fin 128)
    (hk : flags.testBit (8*(j*128+k.val))=true) : fastSupport 32 i j k.val raw := by
  have e := checked h k hk
  unfold cell at e
  dsimp only at e
  unfold fastSupport;dsimp only
  split at e
  · rename_i bad
    rw [if_pos (show field 32 j k.val 0 raw<0 from bad)]
    rcases Bool.or_eq_true_iff.mp e with weakEdge|corners
    · left
      simpa only [Bool.or_eq_true_iff,decide_eq_true_eq,or_assoc,weak] using weakEdge
    · exact Or.inr fun c => of_decide_eq_true ((Enum.allBelow_iff _ _).mp corners c.val c.isLt)
  · rename_i good
    rw [if_neg (show ¬field 32 j k.val 0 raw<0 from good)]
    exact of_decide_eq_true e
#print axioms node_sound
#print axioms cell_sound
end T20.RankSupport
