import T20.Common.Secant
namespace T20.Common
open Real
noncomputable section

theorem reverse_angle {θ p q r c : ℝ} (hp : p∈Set.Icc (0:ℝ) 0.778)
    (hq : q∈Set.Icc (0:ℝ) 0.778) (hr : r∈Set.Icc (0:ℝ) 0.778)
    (hi : θ≤π) (gap : 2*π ≤ θ+alpha p+alpha q+2*alpha r)
    (hc : c∈Set.Icc (0:ℝ) 1) (bound : 4*c≤floorC p+floorC q+2*floorC r) :
    cos θ ≤ 1-8*c^2*(1-c^2) := by
  let x := (alpha p+alpha q+2*alpha r)/4
  have av : c≤cos x := by
    have e := bound.trans (avg_lower hp hq hr)
    exact le_of_mul_le_mul_left e (by norm_num)
  have ran {s} (h : s∈Set.Icc (0:ℝ) 0.778) : alpha s ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr ((by norm_num : (0:ℝ)≤0.479).trans (floor_range h).1)⟩
  have r1 := ran hp
  have r2 := ran hq
  have r3 := ran hr
  have y := arccos_le_arccos av
  rw [arccos_cos (show 0≤x by unfold x; linarith only [r1.1,r2.1,r3.1])
    (show x≤π by unfold x; linarith only [r1.2,r2.2,r3.2,Real.pi_pos])] at y
  have z := arccos_le_pi_div_two.mpr hc.1
  have low : 0≤2*π-4*arccos c := by linarith
  have high : 2*π-4*arccos c≤θ := by unfold x at y; linarith only [y,gap]
  have h := cos_le_cos_of_nonneg_of_le_pi low hi high
  rw [cos_two_pi_sub,show 4*arccos c=2*(2*arccos c) by ring,cos_two_mul,cos_two_mul,
    cos_arccos (by linarith only [hc.1]) hc.2] at h
  linarith only [h]

theorem angle_threshold {θ p q r : ℝ} (hp : p∈Set.Icc (0:ℝ) 0.778)
    (hq : q∈Set.Icc (0:ℝ) 0.778) (hr : r∈Set.Icc (0:ℝ) 0.778)
    (hi : θ≤π) (gap : 2*π ≤ θ+alpha p+alpha q+2*alpha r)
    (mean : p+q≤1.53) (star : p+q+r≤2.247) :
    p*q+√(1-p^2)*√(1-q^2)*cos θ < 0.365 := by
  have lp := (floor_range hp).1
  have lq := (floor_range hq).1
  have lr := (floor_range hr).1
  have len : 1-0.778^2 ≤ √(1-p^2)*√(1-q^2) := by
    have a : 1-0.778^2≤1-p^2 := by nlinarith only [mul_self_le_mul_self hp.1 hp.2]
    have b : 1-0.778^2≤1-q^2 := by nlinarith only [mul_self_le_mul_self hq.1 hq.2]
    have d := mul_le_mul (sqrt_le_sqrt a) (sqrt_le_sqrt b) (sqrt_nonneg _) (sqrt_nonneg _)
    rwa [←sq,sq_sqrt (by norm_num : (0:ℝ)≤1-0.778^2)] at d
  have reduce (v : ℝ) (neg : v≤0) (w : cos θ≤v) :
      √(1-p^2)*√(1-q^2)*cos θ ≤ (1-0.778^2)*v :=
    (mul_le_mul_of_nonneg_left w (by positivity)).trans (mul_le_mul_of_nonpos_right len neg)
  rcases le_total (p+q) 1.44 with a|a
  · have w := reverse_angle hp hq hr hi gap (show (0.479:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num)
      (by linarith only [lp,lq,lr])
    have small := reduce _ (by norm_num) w
    nlinarith only [small,sq_nonneg (p-q),mul_self_le_mul_self (add_nonneg hp.1 hq.1) a]
  · have bp := line_floor (x:=p) ⟨by linarith only [a,hq.2],hp.2⟩
    have bq := line_floor (x:=q) ⟨by linarith only [a,hp.2],hq.2⟩
    have br : line (2.247-p-q) ≤ floorC r := by
      rcases le_total r 0.66 with e|e
      · exact le_trans (by unfold line;linarith only [mean]) (low_floor ⟨hr.1,e⟩)
      · exact le_trans (by unfold line;linarith only [star]) (line_floor ⟨e,hr.2⟩)
    let c := 0.479 + 1.1*(p+q-1.382)/4
    have lo : 0.49≤c := by unfold c; linarith only [a]
    have up : c≤0.52 := by unfold c; linarith only [mean]
    have w := reverse_angle hp hq hr hi gap
      (show c∈Set.Icc (0:ℝ) 1 from ⟨by linarith only [lo], by linarith only [up]⟩)
      (by unfold line at bp bq br;unfold c; linarith only [bp,bq,br])
    have lin : cos θ≤1-8*(c-0.25)*(1-0.52^2) := by
      have l : c-0.25≤c^2 := by nlinarith only [sq_nonneg (c-0.5)]
      have r : 1-0.52^2 ≤ 1-c^2 := by nlinarith only [mul_self_le_mul_self (by linarith only [lo]) up]
      linarith only [w,mul_le_mul l r (by norm_num) (sq_nonneg _)]
    have cut := reduce _ (by linarith only [lo]) lin
    dsimp [c] at cut
    nlinarith only [cut,mean,sq_nonneg (p-q),mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr mean)]
#print axioms angle_threshold
end
end T20.Common
