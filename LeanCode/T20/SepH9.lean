import T20.SepBasis
import T20.SepPoly9
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def p9 (x : ℝ) : ℝ := ((315/128)*x^1 + (-1155/32)*x^3 + (9009/64)*x^5 + (-6435/32)*x^7 + (12155/128)*x^9)

def amp9m0 (x : ℝ) : ℝ := ((315/128)*x^1 + (-1155/32)*x^3 + (9009/64)*x^5 + (-6435/32)*x^7 + (12155/128)*x^9)
def amp9m1 (x : ℝ) : ℝ := ((315/128)*x^0 + (-3465/32)*x^2 + (45045/64)*x^4 + (-45045/32)*x^6 + (109395/128)*x^8)
def amp9m2 (x : ℝ) : ℝ := ((-3465/16)*x^1 + (45045/16)*x^3 + (-135135/16)*x^5 + (109395/16)*x^7)
def amp9m3 (x : ℝ) : ℝ := ((-3465/16)*x^0 + (135135/16)*x^2 + (-675675/16)*x^4 + (765765/16)*x^6)
def amp9m4 (x : ℝ) : ℝ := ((135135/8)*x^1 + (-675675/4)*x^3 + (2297295/8)*x^5)
def amp9m5 (x : ℝ) : ℝ := ((135135/8)*x^0 + (-2027025/4)*x^2 + (11486475/8)*x^4)
def amp9m6 (x : ℝ) : ℝ := ((-2027025/2)*x^1 + (11486475/2)*x^3)
def amp9m7 (x : ℝ) : ℝ := ((-2027025/2)*x^0 + (34459425/2)*x^2)
def amp9m8 (x : ℝ) : ℝ := (34459425*x^1)
def amp9m9 (x : ℝ) : ℝ := (34459425*x^0)

theorem expand9 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    p9 ⟪x,y⟫ =
      1 * amp9m0 (x 0) * amp9m0 (y 0) * phase 0 x y +
      (1/45) * amp9m1 (x 0) * amp9m1 (y 0) * phase 1 x y +
      (1/3960) * amp9m2 (x 0) * amp9m2 (y 0) * phase 2 x y +
      (1/332640) * amp9m3 (x 0) * amp9m3 (y 0) * phase 3 x y +
      (1/25945920) * amp9m4 (x 0) * amp9m4 (y 0) * phase 4 x y +
      (1/1816214400) * amp9m5 (x 0) * amp9m5 (y 0) * phase 5 x y +
      (1/108972864000) * amp9m6 (x 0) * amp9m6 (y 0) * phase 6 x y +
      (1/5230697472000) * amp9m7 (x 0) * amp9m7 (y 0) * phase 7 x y +
      (1/177843714048000) * amp9m8 (x 0) * amp9m8 (y 0) * phase 8 x y +
      (1/3201186852864000) * amp9m9 (x 0) * amp9m9 (y 0) * phase 9 x y := by
  rw [first_planar, phase0 hx hy, phase1 hx hy, phase2 hx hy, phase3 hx hy, phase4 hx hy, phase5 hx hy, phase6 hx hy, phase7 hx hy, phase8 hx hy, phase9 hx hy]
  exact addition9 (x 0) (y 0) (planar x y)

theorem p9_psd {Y : Config} (hy : admissible Y) :
    PosKernel (fun i j => p9 (gram Y i j)) :=
  ((((((((((phase_psd Y 0 amp9m0 (by norm_num : (0:ℝ) ≤ 1)).add
    (phase_psd Y 1 amp9m1 (by norm_num : (0:ℝ) ≤ (1/45)))).add
    (phase_psd Y 2 amp9m2 (by norm_num : (0:ℝ) ≤ (1/3960)))).add
    (phase_psd Y 3 amp9m3 (by norm_num : (0:ℝ) ≤ (1/332640)))).add
    (phase_psd Y 4 amp9m4 (by norm_num : (0:ℝ) ≤ (1/25945920)))).add
    (phase_psd Y 5 amp9m5 (by norm_num : (0:ℝ) ≤ (1/1816214400)))).add
    (phase_psd Y 6 amp9m6 (by norm_num : (0:ℝ) ≤ (1/108972864000)))).add
    (phase_psd Y 7 amp9m7 (by norm_num : (0:ℝ) ≤ (1/5230697472000)))).add
    (phase_psd Y 8 amp9m8 (by norm_num : (0:ℝ) ≤ (1/177843714048000)))).add
    (phase_psd Y 9 amp9m9 (by norm_num : (0:ℝ) ≤ (1/3201186852864000)))).congr
    (fun i j => expand9 (hy.2 i) (hy.2 j))

end T20.Separation
