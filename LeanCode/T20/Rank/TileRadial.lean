import T20.Rank.TileColumns
namespace T20.Rank.Tile
open Finset CaseGeometry Faces
noncomputable section

theorem extra_sum (r : R) (Y : Config) (f : Fin 36) (a : A) :
    (∑ j : J, (shift r f a j:ℝ) * (2^26 *
      FaceEdge.feature (Fin.natAdd 7 j) (prod r Y (pick r f a)) (length r Y (pick r f a)))) =
    2^54 * ((if sign (graph r) (corner36 f a)=0 then -1 else 1)*transfer r Y (pick r f a)) := by
  rw [transfer,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have feature (t d : ℝ) (j : J) : FaceEdge.feature (Fin.natAdd 7 j) t d =
      FaceEdge.feature (Fin.ofNat 11 (7+j.val)) t 1 := by fin_cases j <;> rfl
  rw [feature,shift,Int.cast_mul]
  by_cases hs : sign (graph r) (corner36 f a) = 0 <;> simp [signed,hs] <;> ring!

theorem radial_estimate (r : R) {Y : Config} (hy : admissible Y) (f : Fin 36) (a : A) :
    (∑ l : Fin 11,(coefficients r f a l:ℝ) * (2^26 *
       FaceEdge.feature l (prod r Y (pick r f a)) (length r Y (pick r f a)))) - 6*2^26 ≤
    2^54 * radial r Y f a := by
  let e := pick r f a
  have loss : (2:ℝ)^26 * Radial.price (primary r e) (prod r Y e)-12*2^26 ≤
      2^54 * charge r Y (edgeRecord (graph r) e) := by
    rw [charge,(labels (graph r) e).1,(labels (graph r) e).2]
    have h := unround Y hy (matrixFor r) (left (graph r) e) (right (graph r) e)
    dsimp only at h
    rw [Harmonic.dot3_inner] at h
    exact h
  unfold coefficients
  rw [Fin.sum_univ_add (a:=7) (b:=4)]
  simp only [Fin.append_left,Fin.append_right]
  rw [primary_sum r hy, extra_sum r Y f a, radial]
  dsimp only [e] at loss
  linarith only [loss]

theorem radial_bound (r : R) {Y : Config} (hy : admissible Y) (f : Fin 36) (a : A)
    {x : Knot} {U V : ℤ} (control : Controls x (coefficients r f a) U V)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (atBin : prod r Y (pick r f a)=(x.left:ℝ) +
      ((x.right:ℝ)-(x.left:ℝ))*s) :
    (1-s)*(U:ℝ)+s*(V:ℝ) ≤ 2^36 * radial r Y f a := by
  have upper := from_controls control (first_nonneg r f a) s _ _ hs.1 hs.2 atBin
    (length_pos r hy _) (length_sq r hy _)
  linarith only [upper.trans (radial_estimate r hy f a)]

#print axioms radial_bound
end
end T20.Rank.Tile
