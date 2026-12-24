import T20.Rank.Tile
import T20.FaceEdgeVerified
namespace T20.Rank.Tile
open Finset
noncomputable section

/-- The 8, 16, 32 and 64 grids share 120 stored intervals. The 128 grid adds
a further family of checked integer controls. -/
inductive Knot where
  | coarse (x : Fin 120)
  | fine (x : Fin 128)

def Knot.left : Knot → ℚ
  | .coarse x => FaceEdge.left x
  | .fine x => Edge128.left x

def Knot.right : Knot → ℚ
  | .coarse x => FaceEdge.right x
  | .fine x => Edge128.right x

def Knot.stored : Knot → Fin 7 → Fin 11 → ℤ
  | .coarse x => FaceEdge.stored x
  | .fine x => Edge128.stored x

theorem Knot.table (x : Knot) (s t r : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (atBin : t=(x.left:ℝ)+((x.right:ℝ)-(x.left:ℝ))*s) (hr : 0 < r)
    (ch : r^2=2-2*t) (g : Fin 11 → ℤ) (g0 : 0 ≤ g 0) :
    (∑ j, FaceEdge.weight s j * ((∑ l,(g l:ℝ)*(x.stored j l:ℝ)) +
      ∑ l, ((min 0 (g l):ℤ):ℝ))) ≤ ∑ l,(g l:ℝ)*(2^26*FaceEdge.feature l t r) := by
  cases x with
  | coarse i => exact FaceEdge.table_bound i s t r hs ht atBin hr ch g g0
  | fine i => exact Edge128.signed_cell i (Edge128.all_edges i) s t r hs ht atBin hr ch g g0

def lineNumerator (x : Knot) (j : Fin 7) (g : Fin 11 → ℤ) :=
  (∑ l,g l*x.stored j l) + (∑ l,min 0 (g l)) - 6*2^26

/-- The two proposed endpoints are checked against all seven controls. -/
def Controls (x : Knot) (g : Fin 11 → ℤ) (U V : ℤ) :=
  ∀ j : Fin 7, ((6-(j.val:ℤ))*U+j.val*V)*262144 ≤ 6*lineNumerator x j g

theorem from_controls {x : Knot} {g : Fin 11 → ℤ} {A B : ℤ}
    (h : Controls x g A B) (g0 : 0 ≤ g 0) (s t r : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) (atBin : t=(x.left:ℝ)+
       ((x.right:ℝ)-(x.left:ℝ))*s)
    (hr : 0 < r) (ch : r^2=2-2*t) :
    ((1-s)*(A:ℝ)+s*(B:ℝ))*262144 ≤
      (∑ l : Fin 11,(g l:ℝ)*(2^26*FaceEdge.feature l t r)) - 6*2^26 := by
  let w := FaceEdge.weight s
  have wt : ∑ j,w j=1 := FaceEdge.weight_total s
  have wm : ∑ j,w j*(j.val:ℝ)=6*s := FaceEdge.weight_mean s
  let U := (A:ℝ)
  let V := (B:ℝ)
  let G (j : Fin 7) := (∑ l : Fin 11,(g l:ℝ)*(x.stored j l:ℝ)) +
    ∑ l : Fin 11,((min 0 (g l):ℤ):ℝ)
  have pts (j : Fin 7) : (((6:ℝ)-j.val)*U+j.val*V)*262144 ≤ 6*(G j-6*2^26) := by
    have q := h j
    have lift := Int.cast_le (R:=ℝ) |>.mpr q
    simpa only [G,U,V,lineNumerator,Int.cast_mul,Int.cast_sum,Int.cast_sub,
      Int.cast_add,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] using lift
  have up (j : Fin 7) := mul_le_mul_of_nonneg_left (pts j) (FaceEdge.weight_nonneg _ hs ht j)
  have sum := sum_le_sum (s:=univ) fun j _ => up j
  have left (j : Fin 7) : w j * (((6-j.val)*U+j.val*V)*262144) =
      ((w j*6-w j*j.val)*U+w j*j.val*V)*262144 := by ring
  have right (j : Fin 7) : w j*(6*(G j-6*2^26)) = (w j*G j-w j*(6*2^26))*6 := by ring
  change (∑ j,w j*((((6:ℝ)-j.val)*U+j.val*V)*262144)) ≤ ∑ j,w j*(6*(G j-6*2^26)) at sum
  simp only [left,right,← sum_mul,sum_sub_distrib,sum_add_distrib,wt,wm,one_mul] at sum
  have budget := x.table s t r hs ht atBin hr ch g g0
  change (∑ j,w j*G j) ≤ _ at budget
  change ((1-s)*U+s*V)*262144 ≤ _
  linarith only [budget,sum]

#print axioms from_controls
end
end T20.Rank.Tile
