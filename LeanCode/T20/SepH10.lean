import T20.SepBasis
import T20.SepPoly10
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def p10 (x : ℝ) : ℝ := ((-63/256)*x^0 + (3465/256)*x^2 + (-15015/128)*x^4 + (45045/128)*x^6 + (-109395/256)*x^8 + (46189/256)*x^10)

def amp10m0 (x : ℝ) : ℝ := ((-63/256)*x^0 + (3465/256)*x^2 + (-15015/128)*x^4 + (45045/128)*x^6 + (-109395/256)*x^8 + (46189/256)*x^10)
def amp10m1 (x : ℝ) : ℝ := ((3465/128)*x^1 + (-15015/32)*x^3 + (135135/64)*x^5 + (-109395/32)*x^7 + (230945/128)*x^9)
def amp10m2 (x : ℝ) : ℝ := ((3465/128)*x^0 + (-45045/32)*x^2 + (675675/64)*x^4 + (-765765/32)*x^6 + (2078505/128)*x^8)
def amp10m3 (x : ℝ) : ℝ := ((-45045/16)*x^1 + (675675/16)*x^3 + (-2297295/16)*x^5 + (2078505/16)*x^7)
def amp10m4 (x : ℝ) : ℝ := ((-45045/16)*x^0 + (2027025/16)*x^2 + (-11486475/16)*x^4 + (14549535/16)*x^6)
def amp10m5 (x : ℝ) : ℝ := ((2027025/8)*x^1 + (-11486475/4)*x^3 + (43648605/8)*x^5)
def amp10m6 (x : ℝ) : ℝ := ((2027025/8)*x^0 + (-34459425/4)*x^2 + (218243025/8)*x^4)
def amp10m7 (x : ℝ) : ℝ := ((-34459425/2)*x^1 + (218243025/2)*x^3)
def amp10m8 (x : ℝ) : ℝ := ((-34459425/2)*x^0 + (654729075/2)*x^2)
def amp10m9 (x : ℝ) : ℝ := (654729075*x^1)
def amp10m10 (x : ℝ) : ℝ := (654729075*x^0)

theorem expand10 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p10 ⟪x,y⟫ =
      1 * amp10m0 (x 0) * amp10m0 (y 0) * phase 0 x y +
      (1/55) * amp10m1 (x 0) * amp10m1 (y 0) * phase 1 x y +
      (1/5940) * amp10m2 (x 0) * amp10m2 (y 0) * phase 2 x y +
      (1/617760) * amp10m3 (x 0) * amp10m3 (y 0) * phase 3 x y +
      (1/60540480) * amp10m4 (x 0) * amp10m4 (y 0) * phase 4 x y +
      (1/5448643200) * amp10m5 (x 0) * amp10m5 (y 0) * phase 5 x y +
      (1/435891456000) * amp10m6 (x 0) * amp10m6 (y 0) * phase 6 x y +
      (1/29640619008000) * amp10m7 (x 0) * amp10m7 (y 0) * phase 7 x y +
      (1/1600593426432000) * amp10m8 (x 0) * amp10m8 (y 0) * phase 8 x y +
      (1/60822550204416000) * amp10m9 (x 0) * amp10m9 (y 0) * phase 9 x y +
      (1/1216451004088320000) * amp10m10 (x 0) * amp10m10 (y 0) * phase 10 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy, phase7 hx hy, phase8 hx hy, phase9 hx hy, phase10 hx hy]
  exact addition10 (x 0) (y 0) (planar x y)

theorem p10_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p10 (gram Y i j)) :=
  (((((((((((phase_psd Y 0 amp10m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp10m1 (by norm_num : (0:ℝ) ≤ (1/55)))).add
    (phase_psd Y 2 amp10m2 (by norm_num : (0:ℝ) ≤ (1/5940)))).add
    (phase_psd Y 3 amp10m3 (by norm_num : (0:ℝ) ≤ (1/617760)))).add
    (phase_psd Y 4 amp10m4 (by norm_num : (0:ℝ) ≤ (1/60540480)))).add
    (phase_psd Y 5 amp10m5 (by norm_num : (0:ℝ) ≤ (1/5448643200)))).add
    (phase_psd Y 6 amp10m6 (by norm_num : (0:ℝ) ≤ (1/435891456000)))).add
    (phase_psd Y 7 amp10m7 (by norm_num : (0:ℝ) ≤ (1/29640619008000)))).add
    (phase_psd Y 8 amp10m8 (by norm_num : (0:ℝ) ≤ (1/1600593426432000)))).add
    (phase_psd Y 9 amp10m9 (by norm_num : (0:ℝ) ≤ (1/60822550204416000)))).add
    (phase_psd Y 10 amp10m10 (by norm_num : (0:ℝ) ≤ (1/1216451004088320000)))).congr
    (fun i j => expand10 (hy.2 i) (hy.2 j))

end T20.Separation
