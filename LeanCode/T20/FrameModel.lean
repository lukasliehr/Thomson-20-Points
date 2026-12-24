import T20.LocalRotation
import T20.Candidate
namespace T20.Local
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem ip3 (x y : V) : inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]

private def triple (x y z : ℝ) (v : V) :=
  (inner ℝ (turn 0 x y z) v)^2+(inner ℝ (turn 1 x y z) v)^2+(inner ℝ (turn 2 x y z) v)^2

private theorem triple_eq (x y z : ℝ) (v : V) : triple x y z v =
    (3/2)*(x^2+y^2)*((v 0)^2+(v 1)^2)+3*z^2*(v 2)^2 := by
  simp only [triple,ip3]
  change (((1*x-0*y)*v 0+(0*x+1*y)*v 1+z*v 2)^2+
          (((-1/2)*x-(Real.sqrt 3/2)*y)*v 0+((Real.sqrt 3/2)*x+(-1/2)*y)*v 1+z*v 2)^2+
          (((-1/2)*x-(-Real.sqrt 3/2)*y)*v 0+((-Real.sqrt 3/2)*x+(-1/2)*y)*v 1+z*v 2)^2) = _
  linear_combination ((x*v 1-y*v 0)^2/2)*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

private theorem sum_labels (f : Fin 20 → ℝ) : (∑ i,f i) =
    f 4 + f 13 + (f 2+f 10+f 7) + (f 19+f 14+f 5) + (f 9+f 11+f 3) +
    (f 0+f 18+f 8) + (f 15+f 16+f 12) + (f 6+f 17+f 1) := by
  calc
    _ = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by simp [Fin.sum_univ_succ, ← add_assoc]
    _ = _ := by ac_rfl

private def radius (z : ℝ) := Real.sqrt (1-z^2)
private theorem rad_sq (z : ℝ) (h : -1 ≤ z ∧ z ≤ 1) : (radius z)^2 = 1-z^2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+z by linarith [h.1])]

theorem frame_candidate (p : Fin 3 → ℝ) (hb : CandidateBox p) : Frame (conf p) := by
  intro v
  let a := p 0; let b := p 1; let c := p 2
  have ha : 693/1000 ≤ a ∧ a ≤ 694/1000 := hb.1
  have hB : 542/1000 ≤ b ∧ b ≤ 543/1000 := hb.2.1
  have hc : 819/1000 ≤ c ∧ c ≤ 820/1000 := hb.2.2
  have hrA := rad_sq a (by constructor <;> linarith [ha.1,ha.2])
  have hrB := rad_sq b (by constructor <;> linarith [hB.1,hB.2])
  have hrC := rad_sq c (by constructor <;> linarith [hc.1,hc.2])
  have hrad (t : ℝ) : radius (-t)=radius t := by simp [radius]
  have up (z : ℝ) : (radius z/2)^2+(Real.sqrt 3*radius z/2)^2=(radius z)^2 := by
    linear_combination (radius z)^2/4*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have e : (∑ i, (inner ℝ (conf p i) v)^2) =
      (9-3*(a^2+b^2))*((v 0)^2+(v 1)^2)+(2+6*(a^2+b^2))*(v 2)^2 := by
    rw [sum_labels]
    change (inner ℝ (!₂[0,0,1] : V) v)^2+(inner ℝ (!₂[0,0,-1] : V) v)^2+
      triple (radius a/2) (Real.sqrt 3*radius a/2) a v+
      triple (radius (-a)/2) (Real.sqrt 3*radius (-a)/2) (-a) v+
      triple (radius b) 0 b v+triple (radius (-b)) 0 (-b) v+
      triple c (1*radius c) 0 v+triple c ((-1)*radius c) 0 v = _
    have n : inner ℝ (!₂[0,0,1] : V) v = v 2 := by rw [ip3]; change 0*v 0+0*v 1+1*v 2=_; ring
    have s : inner ℝ (!₂[0,0,-1] : V) v = -(v 2) := by rw [ip3]; change 0*v 0+0*v 1+(-1)*v 2=_; ring
    simp only [n,s,triple_eq,hrad,up,hrA,hrB,hrC,neg_sq,zero_pow (by decide : 2 ≠ 0),add_zero,one_mul,neg_one_mul]
    ring
  have lowZ : (6.64:ℝ) ≤ 2+6*(a^2+b^2) := by
    nlinarith only [(sq_le_sq₀ (by norm_num) (by linarith [ha.1])).mpr ha.1,
      (sq_le_sq₀ (by norm_num) (by linarith [hB.1])).mpr hB.1]
  have lowXY : (6.64:ℝ) ≤ 9-3*(a^2+b^2) := by
    nlinarith only [(sq_le_sq₀ (by linarith [ha.1]) (by norm_num)).mpr ha.2,
      (sq_le_sq₀ (by linarith [hB.1]) (by norm_num)).mpr hB.2]
  rw [e,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  nlinarith only [mul_nonneg (sub_nonneg.mpr lowZ) (sq_nonneg (v 2)),
    mul_nonneg (sub_nonneg.mpr lowXY) (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)))]
#print axioms frame_candidate
end
end T20.Local
