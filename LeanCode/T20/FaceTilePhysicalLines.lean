import T20.FaceTileFactors
import T20.FaceEdgeVerified
import T20.FaceLeaf0PhysicalGram
namespace T20.FaceTile
open Finset
noncomputable section
private theorem expression (p : Seed) (f : Fin 36) (a : Axis) (x : Nat) (j : Fin 7) :
    (adjusted p f a x j:ℝ) =
      (∑ k : Fin 11,(coefficients p f a k:ℝ)*(FaceEdge.stored (Fin.ofNat 120 x) j k:ℝ)) +
      (∑ k : Fin 11,((min 0 (coefficients p f a k):ℤ):ℝ)) - 6*2^26 := by
  simp only [adjusted,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,FaceLeaf0.total_real,FaceEdge.stored,unsignedLine]
  simp only [mul_comm (FacePilot.signed _ _ _:ℝ)]; ring

theorem line_physical (p : Seed) (f : Fin 36) (a : Axis) (k : Fin (allKnots p))
    (linesOK : validLines p f) (factorsOK : matchesFactors p f) (s t r : ℝ)
    (hs : 0≤s) (ht : s≤1) (atBin : t=(FaceEdge.left (Fin.ofNat 120 k.val):ℝ) +
       ((FaceEdge.right (Fin.ofNat 120 k.val):ℝ)-(FaceEdge.left (Fin.ofNat 120 k.val):ℝ))*s)
    (hr : 0<r) (ch : r^2 = 2-2*t) :
    ((1-s)*(stored p f a k false:ℝ)+s*(stored p f a k true:ℝ))*262144 ≤
      (∑ l : Fin 11,(coefficients p f a l:ℝ)*(2^26*FaceEdge.feature l t r)) - 6*2^26 := by
  let w := FaceEdge.weight s
  have wt : ∑ j,w j=1 := FaceEdge.weight_total s
  have wm : ∑ j,w j*(j.val:ℝ)=6*s := FaceEdge.weight_mean s
  let U := (stored p f a k false:ℝ)
  let V := (stored p f a k true:ℝ)
  let G (j : Fin 7) := (∑ l : Fin 11,(coefficients p f a l:ℝ)*(FaceEdge.stored (Fin.ofNat 120 k.val) j l:ℝ)) +
      ∑ l : Fin 11,((min 0 (coefficients p f a l):ℤ):ℝ)
  have pts (j : Fin 7) : (((6:ℝ)-j.val)*U+j.val*V)*262144 ≤ 6*(G j-6*2^26) := by
    have q := linesOK a k j
    rw [Nat.cast_sub (by omega : j.val≤6)] at q
    rw [← show (adjusted p f a k j:ℝ) = G j-6*2^26 from expression p f a k j]
    dsimp only [U,V]
    exact_mod_cast q
  have up (j : Fin 7) := mul_le_mul_of_nonneg_left (pts j) (FaceEdge.weight_nonneg _ hs ht j)
  have sum := sum_le_sum (s := (univ : Finset (Fin 7))) fun j _ => up j
  have left (j : Fin 7) : w j * (((6-j.val)*U+j.val*V)*262144) =
      ((w j*6-w j*j.val)*U+w j*j.val*V)*262144 := by ring
  have right (j : Fin 7) : w j*(6*(G j-6*2^26)) = (w j*G j-w j*(6*2^26))*6 := by ring
  change (∑ j,w j*((((6:ℝ)-j.val)*U+j.val*V)*262144)) ≤ ∑ j,w j*(6*(G j-6*2^26)) at sum
  simp only [left,right,← sum_mul,sum_sub_distrib,sum_add_distrib,wt,wm,one_mul] at sum
  have g0 : 0 ≤ coefficients p f a 0 := by
    have e := ((factorsOK.1 a).2.1 (0:Fin 11))
    change coefficients p f a 0 = (2:ℤ)^28 at e
    rw [e]; decide
  have budget := FaceEdge.table_bound (Fin.ofNat 120 k.val) s t r hs ht atBin hr ch (fun l => coefficients p f a l) g0
  change (∑ j,w j*G j) ≤ _ at budget
  change ((1-s)*U+s*V)*262144 ≤ _
  linarith only [budget,sum]
#print axioms line_physical
end
end T20.FaceTile
