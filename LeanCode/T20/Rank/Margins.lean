import T20.Rank.PriceRegistry
import T20.FaceLeaf0Real
namespace T20.Rank
open Finset
noncomputable section
noncomputable def marginParts : Fin 37 → Nat := ![fileSlice% "work/rank/prices/margins.bin" 0 9984,
fileSlice% "work/rank/prices/margins.bin" 9984 9984,
fileSlice% "work/rank/prices/margins.bin" 19968 9984,
fileSlice% "work/rank/prices/margins.bin" 29952 9984,
fileSlice% "work/rank/prices/margins.bin" 39936 9984,
fileSlice% "work/rank/prices/margins.bin" 49920 9984,
fileSlice% "work/rank/prices/margins.bin" 59904 9984,
fileSlice% "work/rank/prices/margins.bin" 69888 9984,
fileSlice% "work/rank/prices/margins.bin" 79872 9984,
fileSlice% "work/rank/prices/margins.bin" 89856 9984,
fileSlice% "work/rank/prices/margins.bin" 99840 9984,
fileSlice% "work/rank/prices/margins.bin" 109824 9984,
fileSlice% "work/rank/prices/margins.bin" 119808 9984,
fileSlice% "work/rank/prices/margins.bin" 129792 9984,
fileSlice% "work/rank/prices/margins.bin" 139776 9984,
fileSlice% "work/rank/prices/margins.bin" 149760 9984,
fileSlice% "work/rank/prices/margins.bin" 159744 9984,
fileSlice% "work/rank/prices/margins.bin" 169728 9984,
fileSlice% "work/rank/prices/margins.bin" 179712 9984,
fileSlice% "work/rank/prices/margins.bin" 189696 9984,
fileSlice% "work/rank/prices/margins.bin" 199680 9984,
fileSlice% "work/rank/prices/margins.bin" 209664 9984,
fileSlice% "work/rank/prices/margins.bin" 219648 9984,
fileSlice% "work/rank/prices/margins.bin" 229632 9984,
fileSlice% "work/rank/prices/margins.bin" 239616 9984,
fileSlice% "work/rank/prices/margins.bin" 249600 9984,
fileSlice% "work/rank/prices/margins.bin" 259584 9984,
fileSlice% "work/rank/prices/margins.bin" 269568 9984,
fileSlice% "work/rank/prices/margins.bin" 279552 9984,
fileSlice% "work/rank/prices/margins.bin" 289536 9984,
fileSlice% "work/rank/prices/margins.bin" 299520 9984,
fileSlice% "work/rank/prices/margins.bin" 309504 9984,
fileSlice% "work/rank/prices/margins.bin" 319488 9984,
fileSlice% "work/rank/prices/margins.bin" 329472 9984,
fileSlice% "work/rank/prices/margins.bin" 339456 9984,
fileSlice% "work/rank/prices/margins.bin" 349440 9984,
fileSlice% "work/rank/prices/margins.bin" 359424 5304]
def marginFor (r : Fin 1169) := Routing.bytes (marginParts ⟨r.val/32,by omega⟩) (312*(r.val%32)) 312
def marginWord (r : Fin 1169) (j : Nat) := FacePilot.signed (marginFor r) 64 j
def matrixWord (r : Fin 1169) (i : Nat) := FacePilot.signed (matrixFor r) 32 i
def marginsPass (r : Fin 1169) := CAP.frcN (matrixFor r) fun x => CAP.frcN (pricesFor r) fun p =>
  CAP.frcN (marginFor r) fun z =>
    let read := FacePilot.signed z 64
    let X := FacePilot.signed x 32
    read 36 == -(FacePilot.total (fun k => X k*X k) 500)/64 &&
    read 37 == -(FacePilot.total (fun i => FaceLeaf0.angleCost (X (500+i))) 20) &&
    read 36+read 37+FacePilot.total (fee p) 190+FacePilot.total read 36 == read 38 &&
    150881568334*2^36 < read 38*10^9
private theorem force_nat {α} (z : ℕ) (k : Nat → α) : CAP.frcN z k=k z := rfl
private theorem sum_eq (f : Nat → ℤ) (n : Nat) : FacePilot.total f n = ∑ i ∈ range n,f i := by
  induction n with | zero => simp [FacePilot.total] | succ n ih => rw [FacePilot.total,ih,sum_range_succ]

theorem strict_margin (r : Fin 1169) (ok : marginsPass r=true) :
    150881568334/(10:ℝ)^9 <
      (-(∑ k ∈ range 500,(matrixWord r k:ℝ)^2)/64 -
        (∑ i ∈ range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048) +
        (∑ h ∈ range 190,(fee (pricesFor r) h:ℝ)) + (∑ f ∈ range 36,(marginWord r f:ℝ)))/2^36 := by
  simp only [marginsPass,force_nat,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tr,ang⟩,total⟩,paid⟩ := ok
  change marginWord r 36= -FacePilot.total (fun k => matrixWord r k*matrixWord r k) 500/64 at tr
  change marginWord r 37= -FacePilot.total (fun i => FaceLeaf0.angleCost (matrixWord r (500+i))) 20 at ang
  change marginWord r 36+marginWord r 37+FacePilot.total (fee (pricesFor r)) 190+FacePilot.total (marginWord r) 36 = marginWord r 38 at total
  change 150881568334*2^36 < marginWord r 38*10^9 at paid
  have t := Int.ediv_mul_le (-(FacePilot.total (fun k => matrixWord r k*matrixWord r k) 500)) (by decide : (64:ℤ)≠0)
  rw [← tr,sum_eq] at t
  have trace : (marginWord r 36:ℝ)*64 ≤ -(∑ k ∈ range 500,(matrixWord r k:ℝ)^2) := by
    exact_mod_cast (show marginWord r 36*64 ≤ -(∑ k ∈ range 500,(matrixWord r k)^2) from by simpa [sq] using t)
  have angle : (marginWord r 37:ℝ) ≤ -(∑ i ∈ range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048) := by
    rw [ang,sum_eq,Int.cast_neg,Int.cast_sum]
    exact neg_le_neg (sum_le_sum fun i _ => FaceLeaf0.angle_rounding _)
  rw [sum_eq,sum_eq] at total
  have sumid : (marginWord r 36:ℝ)+marginWord r 37+ (∑ h ∈ range 190,(fee (pricesFor r) h:ℝ)) + (∑ f ∈ range 36,(marginWord r f:ℝ)) = marginWord r 38 := by exact_mod_cast total
  have strict : 150881568334*(2:ℝ)^36 < (marginWord r 38:ℝ)*10^9 := by exact_mod_cast paid
  linarith only [strict,sumid,trace,angle]
#print axioms strict_margin
end
end T20.Rank
