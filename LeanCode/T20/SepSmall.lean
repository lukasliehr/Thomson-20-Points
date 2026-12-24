import T20.SepBasis
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


theorem addition1 (u v a : ℝ) : (1*(u*v+a)^1) =
      1*(1*u^1)*(1*v^1)*1 +
      1*(1*u^0)*(1*v^0)*(1*a^1*((1-u^2)*(1-v^2))^0) := by
  ring



theorem addition2 (u v a : ℝ) : ((-1/2)*(u*v+a)^0 + (3/2)*(u*v+a)^2) =
      1*((-1/2)*u^0 + (3/2)*u^2)*((-1/2)*v^0 + (3/2)*v^2)*1 +
      (1/3)*(3*u^1)*(3*v^1)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/12)*(3*u^0)*(3*v^0)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) := by
  ring



theorem addition3 (u v a : ℝ) : ((-3/2)*(u*v+a)^1 + (5/2)*(u*v+a)^3) =
      1*((-3/2)*u^1 + (5/2)*u^3)*((-3/2)*v^1 + (5/2)*v^3)*1 +
      (1/6)*((-3/2)*u^0 + (15/2)*u^2)*((-3/2)*v^0 + (15/2)*v^2)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/60)*(15*u^1)*(15*v^1)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/360)*(15*u^0)*(15*v^0)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) := by
  ring



theorem addition4 (u v a : ℝ) : ((3/8)*(u*v+a)^0 + (-15/4)*(u*v+a)^2 + (35/8)*(u*v+a)^4) =
      1*((3/8)*u^0 + (-15/4)*u^2 + (35/8)*u^4)*((3/8)*v^0 + (-15/4)*v^2 + (35/8)*v^4)*1 +
      (1/10)*((-15/2)*u^1 + (35/2)*u^3)*((-15/2)*v^1 + (35/2)*v^3)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/180)*((-15/2)*u^0 + (105/2)*u^2)*((-15/2)*v^0 + (105/2)*v^2)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/2520)*(105*u^1)*(105*v^1)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/20160)*(105*u^0)*(105*v^0)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) := by
  ring



theorem addition5 (u v a : ℝ) : ((15/8)*(u*v+a)^1 + (-35/4)*(u*v+a)^3 + (63/8)*(u*v+a)^5) =
      1*((15/8)*u^1 + (-35/4)*u^3 + (63/8)*u^5)*((15/8)*v^1 + (-35/4)*v^3 + (63/8)*v^5)*1 +
      (1/15)*((15/8)*u^0 + (-105/4)*u^2 + (315/8)*u^4)*((15/8)*v^0 + (-105/4)*v^2 + (315/8)*v^4)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/420)*((-105/2)*u^1 + (315/2)*u^3)*((-105/2)*v^1 + (315/2)*v^3)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/10080)*((-105/2)*u^0 + (945/2)*u^2)*((-105/2)*v^0 + (945/2)*v^2)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/181440)*(945*u^1)*(945*v^1)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/1814400)*(945*u^0)*(945*v^0)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) := by
  ring



theorem addition6 (u v a : ℝ) : ((-5/16)*(u*v+a)^0 + (105/16)*(u*v+a)^2 + (-315/16)*(u*v+a)^4 + (231/16)*(u*v+a)^6) =
      1*((-5/16)*u^0 + (105/16)*u^2 + (-315/16)*u^4 + (231/16)*u^6)*((-5/16)*v^0 + (105/16)*v^2 + (-315/16)*v^4 + (231/16)*v^6)*1 +
      (1/21)*((105/8)*u^1 + (-315/4)*u^3 + (693/8)*u^5)*((105/8)*v^1 + (-315/4)*v^3 + (693/8)*v^5)*(1*a^1*((1-u^2)*(1-v^2))^0) +
      (1/840)*((105/8)*u^0 + (-945/4)*u^2 + (3465/8)*u^4)*((105/8)*v^0 + (-945/4)*v^2 + (3465/8)*v^4)*(2*a^2*((1-u^2)*(1-v^2))^0 + -1*a^0*((1-u^2)*(1-v^2))^1) +
      (1/30240)*((-945/2)*u^1 + (3465/2)*u^3)*((-945/2)*v^1 + (3465/2)*v^3)*(4*a^3*((1-u^2)*(1-v^2))^0 + -3*a^1*((1-u^2)*(1-v^2))^1) +
      (1/907200)*((-945/2)*u^0 + (10395/2)*u^2)*((-945/2)*v^0 + (10395/2)*v^2)*(8*a^4*((1-u^2)*(1-v^2))^0 + -8*a^2*((1-u^2)*(1-v^2))^1 + 1*a^0*((1-u^2)*(1-v^2))^2) +
      (1/19958400)*(10395*u^1)*(10395*v^1)*(16*a^5*((1-u^2)*(1-v^2))^0 + -20*a^3*((1-u^2)*(1-v^2))^1 + 5*a^1*((1-u^2)*(1-v^2))^2) +
      (1/239500800)*(10395*u^0)*(10395*v^0)*(32*a^6*((1-u^2)*(1-v^2))^0 + -48*a^4*((1-u^2)*(1-v^2))^1 + 18*a^2*((1-u^2)*(1-v^2))^2 + -1*a^0*((1-u^2)*(1-v^2))^3) := by
  ring



def p1 (x : ℝ) : ℝ := (1*x^1)

def amp1m0 (x : ℝ) : ℝ := (1*x^1)
def amp1m1 (x : ℝ) : ℝ := (1*x^0)

theorem expand1 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p1 ⟪x,y⟫ =
      1 * amp1m0 (x 0) * amp1m0 (y 0) * phase 0 x y +
      1 * amp1m1 (x 0) * amp1m1 (y 0) * phase 1 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy]
  exact addition1 (x 0) (y 0) (planar x y)

theorem p1_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p1 (gram Y i j)) :=
  ((phase_psd Y 0 amp1m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp1m1 (by norm_num : (0:ℝ) ≤ 1))).congr
    (fun i j => expand1 (hy.2 i) (hy.2 j))

def p2 (x : ℝ) : ℝ := ((-1/2)*x^0 + (3/2)*x^2)

def amp2m0 (x : ℝ) : ℝ := ((-1/2)*x^0 + (3/2)*x^2)
def amp2m1 (x : ℝ) : ℝ := (3*x^1)
def amp2m2 (x : ℝ) : ℝ := (3*x^0)

theorem expand2 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p2 ⟪x,y⟫ =
      1 * amp2m0 (x 0) * amp2m0 (y 0) * phase 0 x y +
      (1/3) * amp2m1 (x 0) * amp2m1 (y 0) * phase 1 x y +
      (1/12) * amp2m2 (x 0) * amp2m2 (y 0) * phase 2 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy]
  exact addition2 (x 0) (y 0) (planar x y)

theorem p2_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p2 (gram Y i j)) :=
  (((phase_psd Y 0 amp2m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp2m1 (by norm_num : (0:ℝ) ≤ (1/3)))).add
    (phase_psd Y 2 amp2m2 (by norm_num : (0:ℝ) ≤ (1/12)))).congr
    (fun i j => expand2 (hy.2 i) (hy.2 j))

def p3 (x : ℝ) : ℝ := ((-3/2)*x^1 + (5/2)*x^3)

def amp3m0 (x : ℝ) : ℝ := ((-3/2)*x^1 + (5/2)*x^3)
def amp3m1 (x : ℝ) : ℝ := ((-3/2)*x^0 + (15/2)*x^2)
def amp3m2 (x : ℝ) : ℝ := (15*x^1)
def amp3m3 (x : ℝ) : ℝ := (15*x^0)

theorem expand3 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p3 ⟪x,y⟫ =
      1 * amp3m0 (x 0) * amp3m0 (y 0) * phase 0 x y +
      (1/6) * amp3m1 (x 0) * amp3m1 (y 0) * phase 1 x y +
      (1/60) * amp3m2 (x 0) * amp3m2 (y 0) * phase 2 x y +
      (1/360) * amp3m3 (x 0) * amp3m3 (y 0) * phase 3 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy]
  exact addition3 (x 0) (y 0) (planar x y)

theorem p3_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p3 (gram Y i j)) :=
  ((((phase_psd Y 0 amp3m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp3m1 (by norm_num : (0:ℝ) ≤ (1/6)))).add
    (phase_psd Y 2 amp3m2 (by norm_num : (0:ℝ) ≤ (1/60)))).add
    (phase_psd Y 3 amp3m3 (by norm_num : (0:ℝ) ≤ (1/360)))).congr
    (fun i j => expand3 (hy.2 i) (hy.2 j))

def p4 (x : ℝ) : ℝ := ((3/8)*x^0 + (-15/4)*x^2 + (35/8)*x^4)

def amp4m0 (x : ℝ) : ℝ := ((3/8)*x^0 + (-15/4)*x^2 + (35/8)*x^4)
def amp4m1 (x : ℝ) : ℝ := ((-15/2)*x^1 + (35/2)*x^3)
def amp4m2 (x : ℝ) : ℝ := ((-15/2)*x^0 + (105/2)*x^2)
def amp4m3 (x : ℝ) : ℝ := (105*x^1)
def amp4m4 (x : ℝ) : ℝ := (105*x^0)

theorem expand4 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p4 ⟪x,y⟫ =
      1 * amp4m0 (x 0) * amp4m0 (y 0) * phase 0 x y +
      (1/10) * amp4m1 (x 0) * amp4m1 (y 0) * phase 1 x y +
      (1/180) * amp4m2 (x 0) * amp4m2 (y 0) * phase 2 x y +
      (1/2520) * amp4m3 (x 0) * amp4m3 (y 0) * phase 3 x y +
      (1/20160) * amp4m4 (x 0) * amp4m4 (y 0) * phase 4 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy]
  exact addition4 (x 0) (y 0) (planar x y)

theorem p4_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p4 (gram Y i j)) :=
  (((((phase_psd Y 0 amp4m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp4m1 (by norm_num : (0:ℝ) ≤ (1/10)))).add
    (phase_psd Y 2 amp4m2 (by norm_num : (0:ℝ) ≤ (1/180)))).add
    (phase_psd Y 3 amp4m3 (by norm_num : (0:ℝ) ≤ (1/2520)))).add
    (phase_psd Y 4 amp4m4 (by norm_num : (0:ℝ) ≤ (1/20160)))).congr
    (fun i j => expand4 (hy.2 i) (hy.2 j))

def p5 (x : ℝ) : ℝ := ((15/8)*x^1 + (-35/4)*x^3 + (63/8)*x^5)

def amp5m0 (x : ℝ) : ℝ := ((15/8)*x^1 + (-35/4)*x^3 + (63/8)*x^5)
def amp5m1 (x : ℝ) : ℝ := ((15/8)*x^0 + (-105/4)*x^2 + (315/8)*x^4)
def amp5m2 (x : ℝ) : ℝ := ((-105/2)*x^1 + (315/2)*x^3)
def amp5m3 (x : ℝ) : ℝ := ((-105/2)*x^0 + (945/2)*x^2)
def amp5m4 (x : ℝ) : ℝ := (945*x^1)
def amp5m5 (x : ℝ) : ℝ := (945*x^0)

theorem expand5 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p5 ⟪x,y⟫ =
      1 * amp5m0 (x 0) * amp5m0 (y 0) * phase 0 x y +
      (1/15) * amp5m1 (x 0) * amp5m1 (y 0) * phase 1 x y +
      (1/420) * amp5m2 (x 0) * amp5m2 (y 0) * phase 2 x y +
      (1/10080) * amp5m3 (x 0) * amp5m3 (y 0) * phase 3 x y +
      (1/181440) * amp5m4 (x 0) * amp5m4 (y 0) * phase 4 x y +
      (1/1814400) * amp5m5 (x 0) * amp5m5 (y 0) * phase 5 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy]
  exact addition5 (x 0) (y 0) (planar x y)

theorem p5_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p5 (gram Y i j)) :=
  ((((((phase_psd Y 0 amp5m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp5m1 (by norm_num : (0:ℝ) ≤ (1/15)))).add
    (phase_psd Y 2 amp5m2 (by norm_num : (0:ℝ) ≤ (1/420)))).add
    (phase_psd Y 3 amp5m3 (by norm_num : (0:ℝ) ≤ (1/10080)))).add
    (phase_psd Y 4 amp5m4 (by norm_num : (0:ℝ) ≤ (1/181440)))).add
    (phase_psd Y 5 amp5m5 (by norm_num : (0:ℝ) ≤ (1/1814400)))).congr
    (fun i j => expand5 (hy.2 i) (hy.2 j))

def p6 (x : ℝ) : ℝ := ((-5/16)*x^0 + (105/16)*x^2 + (-315/16)*x^4 + (231/16)*x^6)

def amp6m0 (x : ℝ) : ℝ := ((-5/16)*x^0 + (105/16)*x^2 + (-315/16)*x^4 + (231/16)*x^6)
def amp6m1 (x : ℝ) : ℝ := ((105/8)*x^1 + (-315/4)*x^3 + (693/8)*x^5)
def amp6m2 (x : ℝ) : ℝ := ((105/8)*x^0 + (-945/4)*x^2 + (3465/8)*x^4)
def amp6m3 (x : ℝ) : ℝ := ((-945/2)*x^1 + (3465/2)*x^3)
def amp6m4 (x : ℝ) : ℝ := ((-945/2)*x^0 + (10395/2)*x^2)
def amp6m5 (x : ℝ) : ℝ := (10395*x^1)
def amp6m6 (x : ℝ) : ℝ := (10395*x^0)

theorem expand6 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p6 ⟪x,y⟫ =
      1 * amp6m0 (x 0) * amp6m0 (y 0) * phase 0 x y +
      (1/21) * amp6m1 (x 0) * amp6m1 (y 0) * phase 1 x y +
      (1/840) * amp6m2 (x 0) * amp6m2 (y 0) * phase 2 x y +
      (1/30240) * amp6m3 (x 0) * amp6m3 (y 0) * phase 3 x y +
      (1/907200) * amp6m4 (x 0) * amp6m4 (y 0) * phase 4 x y +
      (1/19958400) * amp6m5 (x 0) * amp6m5 (y 0) * phase 5 x y +
      (1/239500800) * amp6m6 (x 0) * amp6m6 (y 0) * phase 6 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy]
  exact addition6 (x 0) (y 0) (planar x y)

theorem p6_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p6 (gram Y i j)) :=
  (((((((phase_psd Y 0 amp6m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp6m1 (by norm_num : (0:ℝ) ≤ (1/21)))).add
    (phase_psd Y 2 amp6m2 (by norm_num : (0:ℝ) ≤ (1/840)))).add
    (phase_psd Y 3 amp6m3 (by norm_num : (0:ℝ) ≤ (1/30240)))).add
    (phase_psd Y 4 amp6m4 (by norm_num : (0:ℝ) ≤ (1/907200)))).add
    (phase_psd Y 5 amp6m5 (by norm_num : (0:ℝ) ≤ (1/19958400)))).add
    (phase_psd Y 6 amp6m6 (by norm_num : (0:ℝ) ≤ (1/239500800)))).congr
    (fun i j => expand6 (hy.2 i) (hy.2 j))

end T20.Separation
