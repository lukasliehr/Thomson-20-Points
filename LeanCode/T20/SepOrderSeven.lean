import T20.SepBasis
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


theorem addition7 (u v a : ℝ) : ((-35/16)*(u*v+a)^1 + (315/16)*(u*v+a)^3 + (-693/16)*(u*v+a)^5 + (429/16)*(u*v+a)^7) =
      1*((-35/16)*u^1 + (315/16)*u^3 + (-693/16)*u^5 + (429/16)*u^7)*((-35/16)*v^1 + (315/16)*v^3 + (-693/16)*v^5 + (429/16)*v^7)*1 +
      (1/28)*((-35/16)*u^0 + (945/16)*u^2 + (-3465/16)*u^4 + (3003/16)*u^6)*((-35/16)*v^0 + (945/16)*v^2 + (-3465/16)*v^4 + (3003/16)*v^6)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/1512)*((945/8)*u^1 + (-3465/4)*u^3 + (9009/8)*u^5)*((945/8)*v^1 + (-3465/4)*v^3 + (9009/8)*v^5)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/75600)*((945/8)*u^0 + (-10395/4)*u^2 + (45045/8)*u^4)*((945/8)*v^0 + (-10395/4)*v^2 + (45045/8)*v^4)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/3326400)*((-10395/2)*u^1 + (45045/2)*u^3)*((-10395/2)*v^1 + (45045/2)*v^3)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/119750400)*((-10395/2)*u^0 + (135135/2)*u^2)*((-10395/2)*v^0 + (135135/2)*v^2)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) +
      (1/3113510400)*(135135*u^1)*(135135*v^1)*(32*a^6*((1-u^2)*(1-v^2))^0 + -48*a^4*((1-u^2)*(1-v^2))^1 + 18*a^2*((1-u^2)*(1-v^2))^2 + -1*a^0*((1-u^2)*(1-v^2))^3) +
      (1/43589145600)*(135135*u^0)*(135135*v^0)*(64*a^7*((1-u^2)*(1-v^2))^0 + -112*a^5*((1-u^2)*(1-v^2))^1 + 56*a^3*((1-u^2)*(1-v^2))^2 + -7*a^1*((1-u^2)*(1-v^2))^3) := by
  ring



def p7 (x : ℝ) : ℝ := ((-35/16)*x^1 + (315/16)*x^3 + (-693/16)*x^5 + (429/16)*x^7)

def amp7m0 (x : ℝ) : ℝ := ((-35/16)*x^1 + (315/16)*x^3 + (-693/16)*x^5 + (429/16)*x^7)
def amp7m1 (x : ℝ) : ℝ := ((-35/16)*x^0 + (945/16)*x^2 + (-3465/16)*x^4 + (3003/16)*x^6)
def amp7m2 (x : ℝ) : ℝ := ((945/8)*x^1 + (-3465/4)*x^3 + (9009/8)*x^5)
def amp7m3 (x : ℝ) : ℝ := ((945/8)*x^0 + (-10395/4)*x^2 + (45045/8)*x^4)
def amp7m4 (x : ℝ) : ℝ := ((-10395/2)*x^1 + (45045/2)*x^3)
def amp7m5 (x : ℝ) : ℝ := ((-10395/2)*x^0 + (135135/2)*x^2)
def amp7m6 (x : ℝ) : ℝ := (135135*x^1)
def amp7m7 (x : ℝ) : ℝ := (135135*x^0)

theorem expand7 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p7 ⟪x,y⟫ =
      1 * amp7m0 (x 0) * amp7m0 (y 0) * phase 0 x y +
      (1/28) * amp7m1 (x 0) * amp7m1 (y 0) * phase 1 x y +
      (1/1512) * amp7m2 (x 0) * amp7m2 (y 0) * phase 2 x y +
      (1/75600) * amp7m3 (x 0) * amp7m3 (y 0) * phase 3 x y +
      (1/3326400) * amp7m4 (x 0) * amp7m4 (y 0) * phase 4 x y +
      (1/119750400) * amp7m5 (x 0) * amp7m5 (y 0) * phase 5 x y +
      (1/3113510400) * amp7m6 (x 0) * amp7m6 (y 0) * phase 6 x y +
      (1/43589145600) * amp7m7 (x 0) * amp7m7 (y 0) * phase 7 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy, phase7 hx hy]
  exact addition7 (x 0) (y 0) (planar x y)

theorem p7_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p7 (gram Y i j)) :=
  ((((((((phase_psd Y 0 amp7m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp7m1 (by norm_num : (0:ℝ) ≤ (1/28)))).add
    (phase_psd Y 2 amp7m2 (by norm_num : (0:ℝ) ≤ (1/1512)))).add
    (phase_psd Y 3 amp7m3 (by norm_num : (0:ℝ) ≤ (1/75600)))).add
    (phase_psd Y 4 amp7m4 (by norm_num : (0:ℝ) ≤ (1/3326400)))).add
    (phase_psd Y 5 amp7m5 (by norm_num : (0:ℝ) ≤ (1/119750400)))).add
    (phase_psd Y 6 amp7m6 (by norm_num : (0:ℝ) ≤ (1/3113510400)))).add
    (phase_psd Y 7 amp7m7 (by norm_num : (0:ℝ) ≤ (1/43589145600)))).congr
    (fun i j => expand7 (hy.2 i) (hy.2 j))

end T20.Separation
