import T20.SepBasis
import T20.SepPoly11
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def p11 (x : ℝ) : ℝ := ((-693/256)*x^1 + (15015/256)*x^3 + (-45045/128)*x^5 + (109395/128)*x^7 + (-230945/256)*x^9 + (88179/256)*x^11)

def amp11m0 (x : ℝ) : ℝ := ((-693/256)*x^1 + (15015/256)*x^3 + (-45045/128)*x^5 + (109395/128)*x^7 + (-230945/256)*x^9 + (88179/256)*x^11)
def amp11m1 (x : ℝ) : ℝ := ((-693/256)*x^0 + (45045/256)*x^2 + (-225225/128)*x^4 + (765765/128)*x^6 + (-2078505/256)*x^8 + (969969/256)*x^10)
def amp11m2 (x : ℝ) : ℝ := ((45045/128)*x^1 + (-225225/32)*x^3 + (2297295/64)*x^5 + (-2078505/32)*x^7 + (4849845/128)*x^9)
def amp11m3 (x : ℝ) : ℝ := ((45045/128)*x^0 + (-675675/32)*x^2 + (11486475/64)*x^4 + (-14549535/32)*x^6 + (43648605/128)*x^8)
def amp11m4 (x : ℝ) : ℝ := ((-675675/16)*x^1 + (11486475/16)*x^3 + (-43648605/16)*x^5 + (43648605/16)*x^7)
def amp11m5 (x : ℝ) : ℝ := ((-675675/16)*x^0 + (34459425/16)*x^2 + (-218243025/16)*x^4 + (305540235/16)*x^6)
def amp11m6 (x : ℝ) : ℝ := ((34459425/8)*x^1 + (-218243025/4)*x^3 + (916620705/8)*x^5)
def amp11m7 (x : ℝ) : ℝ := ((34459425/8)*x^0 + (-654729075/4)*x^2 + (4583103525/8)*x^4)
def amp11m8 (x : ℝ) : ℝ := ((-654729075/2)*x^1 + (4583103525/2)*x^3)
def amp11m9 (x : ℝ) : ℝ := ((-654729075/2)*x^0 + (13749310575/2)*x^2)
def amp11m10 (x : ℝ) : ℝ := (13749310575*x^1)
def amp11m11 (x : ℝ) : ℝ := (13749310575*x^0)

theorem expand11 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p11 ⟪x,y⟫ =
      1 * amp11m0 (x 0) * amp11m0 (y 0) * phase 0 x y +
      (1/66) * amp11m1 (x 0) * amp11m1 (y 0) * phase 1 x y +
      (1/8580) * amp11m2 (x 0) * amp11m2 (y 0) * phase 2 x y +
      (1/1081080) * amp11m3 (x 0) * amp11m3 (y 0) * phase 3 x y +
      (1/129729600) * amp11m4 (x 0) * amp11m4 (y 0) * phase 4 x y +
      (1/14529715200) * amp11m5 (x 0) * amp11m5 (y 0) * phase 5 x y +
      (1/1482030950400) * amp11m6 (x 0) * amp11m6 (y 0) * phase 6 x y +
      (1/133382785536000) * amp11m7 (x 0) * amp11m7 (y 0) * phase 7 x y +
      (1/10137091700736000) * amp11m8 (x 0) * amp11m8 (y 0) * phase 8 x y +
      (1/608225502044160000) * amp11m9 (x 0) * amp11m9 (y 0) * phase 9 x y +
      (1/25545471085854720000) * amp11m10 (x 0) * amp11m10 (y 0) * phase 10 x y +
      (1/562000363888803840000) * amp11m11 (x 0) * amp11m11 (y 0) * phase 11 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy, phase7 hx hy, phase8 hx hy, phase9 hx hy, phase10 hx hy, phase11 hx hy]
  exact addition11 (x 0) (y 0) (planar x y)

theorem p11_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p11 (gram Y i j)) :=
  ((((((((((((phase_psd Y 0 amp11m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp11m1 (by norm_num : (0:ℝ) ≤ (1/66)))).add
    (phase_psd Y 2 amp11m2 (by norm_num : (0:ℝ) ≤ (1/8580)))).add
    (phase_psd Y 3 amp11m3 (by norm_num : (0:ℝ) ≤ (1/1081080)))).add
    (phase_psd Y 4 amp11m4 (by norm_num : (0:ℝ) ≤ (1/129729600)))).add
    (phase_psd Y 5 amp11m5 (by norm_num : (0:ℝ) ≤ (1/14529715200)))).add
    (phase_psd Y 6 amp11m6 (by norm_num : (0:ℝ) ≤ (1/1482030950400)))).add
    (phase_psd Y 7 amp11m7 (by norm_num : (0:ℝ) ≤ (1/133382785536000)))).add
    (phase_psd Y 8 amp11m8 (by norm_num : (0:ℝ) ≤ (1/10137091700736000)))).add
    (phase_psd Y 9 amp11m9 (by norm_num : (0:ℝ) ≤ (1/608225502044160000)))).add
    (phase_psd Y 10 amp11m10 (by norm_num : (0:ℝ) ≤ (1/25545471085854720000)))).add
    (phase_psd Y 11 amp11m11 (by norm_num : (0:ℝ) ≤ (1/562000363888803840000)))).congr
    (fun i j => expand11 (hy.2 i) (hy.2 j))

end T20.Separation
