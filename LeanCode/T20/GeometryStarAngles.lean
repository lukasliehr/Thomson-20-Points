import T20.GeometryProjectedAngles
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
open Real Finset
noncomputable section
namespace T20.GeometrySupportAngle
def L : ℝ := (2835566663/5000000000)
def R : ℝ := (292430717/625000000)
def secant (p : ℝ) := L+(R-L)*(p-0.69)/(0.778-0.69)
theorem endpoint_facts : 0<R ∧ R<L ∧ L<1 ∧ 1-2*R^2<L ∧ 1/2<secant 0.749 := by
  norm_num [R,L,secant]
private theorem secant_poly (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
  0 ≤ 0.798^2*(1-(0.69+(0.778-0.69)*t))-
    (1-0.798^2)*(1+(0.69+(0.778-0.69)*t))*(L+(R-L)*t)^2 := by
  have h0 : 0 ≤ (28049006968072361/625000000000000000000000000)*(1-t)^3 + 3*(2875843361730717512285987/3125000000000000000000000000)*(1-t)^2*t +
    3*(200226703038327604390813/195312500000000000000000000)*(1-t)*t^2+(2917536099218321/48828125000000000000000000)*t^3 := by
    have a := ht.1
    have b := sub_nonneg.mpr ht.2
    positivity
  unfold L R
  linarith only [h0]

theorem secant_lower {p : ℝ} (h : p∈Set.Icc (0.69:ℝ) 0.778) : secant p ≤ cosineFloor 0.798 p := by
  let t := (p-0.69)/(0.778-0.69)
  have ht : t∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr h.1) (by norm_num),
    (div_le_one (by norm_num : (0:ℝ)<0.778-0.69)).mpr (by linarith [h.2])⟩
  have hP : 0.69+(0.778-0.69)*t=p := by dsimp [t];ring
  have h0 := secant_poly t ht
  rw [hP] at h0
  have d : 0<(1-0.798^2)*(1+p) := by nlinarith only [h.1]
  rw [cosineFloor,if_neg (by nlinarith only [h.1] : ¬p≤0.798^2)]
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ d).mpr
  have he : secant p=L+(R-L)*t := by unfold t secant;ring
  rw [he]
  linarith only [h0]

theorem low_floor {p : ℝ} (h : p∈Set.Icc (0:ℝ) 0.69) : L≤cosineFloor 0.798 p := by
  have hL := endpoint_facts
  rw [cosineFloor]
  split_ifs with hq
  · apply Real.le_sqrt_of_sq_le
    have hp : p^2≤(0.798^2)^2 := by nlinarith only [mul_self_le_mul_self h.1 hq]
    have d : 0<1-p^2 := by nlinarith only [hp]
    apply (le_div_iff₀ d).mpr
    unfold L
    linarith only [hp]
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (show 0<(1-0.798^2)*(1+p) by nlinarith only [h.1])).mpr
    unfold L
    linarith only [h.2]

theorem ranges {p : ℝ} (h : p∈Set.Icc (0:ℝ) 0.778) : R≤cosineFloor 0.798 p ∧ cosineFloor 0.798 p≤1 := by
  have ef := endpoint_facts
  constructor
  · by_cases hlow : p≤0.69
    · exact ef.2.1.le.trans (low_floor ⟨h.1,hlow⟩)
    · apply le_trans _ (secant_lower ⟨(le_of_not_ge hlow),h.2⟩)
      unfold secant L R
      norm_num
      linarith only [h.2]
  · rw [cosineFloor]
    have d : 0<1-p^2 := by nlinarith only [mul_self_le_mul_self h.1 h.2]
    split_ifs with e
    · apply Real.sqrt_le_iff.mpr
      exact ⟨zero_le_one,(div_le_iff₀ d).mpr (by nlinarith)⟩
    · apply Real.sqrt_le_iff.mpr
      exact ⟨zero_le_one,(div_le_iff₀ (show 0<(1-0.798^2)*(1+p) by nlinarith only [h.1])).mpr
        (by nlinarith only [le_of_not_ge e])⟩

private theorem low_angle : arccos L+2*arccos R < π := by
  obtain ⟨hr,hl,hu,he,_⟩ := endpoint_facts
  have hp : π-2*arccos R∈Set.Icc (0:ℝ) π :=
    ⟨by linarith only [arccos_le_pi_div_two.mpr hr.le],by linarith only [arccos_nonneg R]⟩
  have c : cos (π-2*arccos R) = 1-2*R^2 := by
    rw [cos_pi_sub,cos_two_mul,cos_arccos (by linarith) (by linarith)]
    ring
  have h := arccos_lt_arccos (neg_one_le_cos (π-2*arccos R)) (c.trans_lt he) hu.le
  rw [arccos_cos hp.1 hp.2] at h
  linarith only [h]

theorem star_threshold (p : Fin 3→ℝ) (hp : ∀ i,p i∈Set.Icc (0:ℝ) 0.778)
    (ha : π ≤ ∑ i,arccos (cosineFloor 0.798 (p i))) :
    2.247 < ∑ i,p i := by
  let c i := cosineFloor 0.798 (p i)
  let α i := arccos (c i)
  have bound (i) : α i ≤ arccos R := arccos_le_arccos (ranges (hp i)).1
  have low (i : Fin 3) : 0.69<p i := by
    refine lt_of_not_ge fun h => ?_
    have h0 : α i ≤ arccos L := arccos_le_arccos (low_floor ⟨(hp i).1,h⟩)
    have h1 : (∑ j∈univ.erase i,α j)≤2*arccos R :=
      (sum_le_sum (fun j _ => bound j)).trans_eq (by simp [card_erase_of_mem])
    change π≤∑ i,α i at ha
    rw [← sum_erase_add _ _ (mem_univ i)] at ha
    linarith only [ha,h0,h1,low_angle]
  have hα (i : Fin 3) : α i∈Set.Icc (-(π/2)) (π/2) :=
    ⟨by linarith [arccos_nonneg (c i),pi_pos],arccos_le_pi_div_two.mpr (endpoint_facts.1.le.trans (ranges (hp i)).1)⟩
  have cen := strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=univ) (w:=fun _:Fin 3 => (1/3:ℝ))
    (fun _ _ => by norm_num) (by norm_num) (fun i _ => hα i)
  have hc (i) : cos (α i)=c i := cos_arccos ((show (-1:ℝ)≤R by linarith only [endpoint_facts.1]).trans (ranges (hp i)).1) (ranges (hp i)).2
  simp only [smul_eq_mul,hc,←mul_sum] at cen
  have hb := cos_le_cos_of_nonneg_of_le_pi (x:=π/3) (y:=(1/3)*∑ i,α i)
    (by linarith [pi_pos]) (by rw [Fin.sum_univ_three]; linarith [(hα 0).2,(hα 1).2,(hα 2).2,pi_pos])
    (by change π≤∑ i,α i at ha; linarith only [ha])
  rw [cos_pi_div_three] at hb
  have hs (i) : secant (p i) ≤ c i := secant_lower ⟨(low i).le,(hp i).2⟩
  rw [Fin.sum_univ_three] at cen ⊢
  have h0:=hs 0;have h1:=hs 1;have h2:=hs 2
  norm_num [secant,L,R] at h0 h1 h2
  linarith only [cen,hb,h0,h1,h2]
#print axioms star_threshold
end T20.GeometrySupportAngle
