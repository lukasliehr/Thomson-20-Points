import T20.FaceNonedgeData
import T20.PairBounds
import T20.FacePilot
namespace T20.FaceNonedge
noncomputable section
open Finset
def col (s : Fin 12) (k : Fin 7) := packed ⟨7*s.val+k.val, by omega⟩
def entry (s : Fin 12) (j : Fin 448) (k : Fin 7) := FacePilot.signed (source s) 64 (7*j.val+k.val)
def binding (s : Fin 12) := ∀ (k : Fin 7) (j : Fin 448),
    (CAP.slot 80 (col s k) j.val : ℤ) - (Pair.bias : ℤ) = entry s j k
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem widths : ∀ (s : Fin 12) (k : Fin 7), Pair.columnOK 448 (col s k) = true := by decide +kernel
theorem lower (s : Fin 12) (g : Fin 7 → ℤ) (threshold : ℤ)
    (hbind : binding s) (hm : ∑ k, |g k| ≤ 2^34) (hf : |threshold| ≤ 2^63)
    (hcheck : Pair.maskOK 448 (Pair.encoded 448 (col s) g 0 threshold) = true) (j : Fin 448) :
    threshold ≤ ∑ k, g k*entry s j k := calc
  _ ≤ Pair.linearValue (col s) g 0 j := Pair.linearLower 448 (col s) g 0 threshold
    (fun k => (Pair.columnDigits (widths s k)).1)
    (fun t ht => Pair.rowMagnitude ht _ _ _ (widths s) hm (by norm_num)) hf hcheck j j.isLt
  _ = _ := by simp only [← fun k => hbind k j,Pair.linearValue,mul_sub,sum_sub_distrib,← sum_mul,add_zero,mul_comm (Pair.bias:ℤ)]
end
end T20.FaceNonedge
