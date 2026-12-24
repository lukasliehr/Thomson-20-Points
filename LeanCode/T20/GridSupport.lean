import T20.FaceCell
import Mathlib.Data.Fin.VecNotation
namespace T20.GridSupport
noncomputable section
open Finset
open scoped BigOperators
def support (q x y z : ℝ) := 1-x^2-y^2-z^2+2*x*y*z-q*(1-x)*(1-y)*(1-z)
def lerp (s x y : ℝ) := (1-s)*x+s*y
def weight (s t u : ℝ) (c : Fin 8) : ℝ :=
  (if c.val.testBit 0 then s else 1-s)*(if c.val.testBit 1 then t else 1-t)*(if c.val.testBit 2 then u else 1-u)
def corner (x0 x1 y0 y1 z0 z1 : ℝ) (c : Fin 8) : ℝ × ℝ × ℝ :=
  (if c.val.testBit 0 then x1 else x0,if c.val.testBit 1 then y1 else y0,if c.val.testBit 2 then z1 else z0)
def cornerS (q x0 x1 y0 y1 z0 z1 : ℝ) (c : Fin 8) : ℝ :=
  let p := corner x0 x1 y0 y1 z0 z1 c
  support q p.1 p.2.1 p.2.2
private theorem sum8 (f : Fin 8 → ℝ) : (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  simp [Fin.sum_univ_succ,← add_assoc]

theorem weight_nonneg {s t u : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) (c : Fin 8) :
    0 ≤ weight s t u c := by
  unfold weight
  apply mul_nonneg
  · apply mul_nonneg <;> split
    · exact hs.1
    · exact sub_nonneg.mpr hs.2
    · exact ht.1
    · exact sub_nonneg.mpr ht.2
  · split
    · exact hu.1
    · exact sub_nonneg.mpr hu.2

theorem weight_sum (s t u : ℝ) : ∑ c, weight s t u c = 1 := by
  rw [sum8]
  change (1-s)*(1-t)*(1-u) + s*(1-t)*(1-u) + (1-s)*t*(1-u) + s*t*(1-u) + (1-s)*(1-t)*u + s*(1-t)*u + (1-s)*t*u + s*t*u = 1
  ring
theorem curvature (s t u q x0 x1 y0 y1 z0 z1 : ℝ) :
    support q (lerp s x0 x1) (lerp t y0 y1) (lerp u z0 z1) =
    FaceCell.mean (weight s t u) (cornerS q x0 x1 y0 y1 z0 z1) +
      s*(1-s)*(x1-x0)^2 + t*(1-t)*(y1-y0)^2 + u*(1-u)*(z1-z0)^2 := by
  unfold FaceCell.mean
  rw [sum8]
  change _ = (((1-s)*(1-t)*(1-u))*support q x0 y0 z0 + (s*(1-t)*(1-u))*support q x1 y0 z0 + ((1-s)*t*(1-u))*support q x0 y1 z0 + (s*t*(1-u))*support q x1 y1 z0 + ((1-s)*(1-t)*u)*support q x0 y0 z1 + (s*(1-t)*u)*support q x1 y0 z1 + ((1-s)*t*u)*support q x0 y1 z1 + (s*t*u)*support q x1 y1 z1) + _ + _ + _
  unfold lerp support
  ring

theorem support_majorant (s t u q x0 x1 y0 y1 z0 z1 : ℝ) (err : ℝ) (r : Fin 8 → ℝ)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
    (rv : ∀ i, cornerS q x0 x1 y0 y1 z0 z1 i ≤ r i)
    (he : ((x1-x0)^2+(y1-y0)^2+(z1-z0)^2)/4 ≤ err) :
    support q (lerp s x0 x1) (lerp t y0 y1) (lerp u z0 z1) ≤ FaceCell.mean (weight s t u) r + err := by
  have b (a v : ℝ) : a*(1-a)*v^2 ≤ v^2/4 := by nlinarith only [sq_nonneg ((2*a-1)*v)]
  have m : FaceCell.mean (weight s t u) (cornerS q x0 x1 y0 y1 z0 z1) ≤ FaceCell.mean (weight s t u) r :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rv i) (weight_nonneg hs ht hu i)
  rw [curvature]
  linarith only [m,he,b s (x1-x0),b t (y1-y0),b u (z1-z0)]
#print axioms support_majorant
end
end T20.GridSupport
