import T20.SepHarmonic
import T20.SepSmall
import T20.SepOrderSeven
import T20.SepH9
import T20.SepH10
import T20.SepH11
/-! Completion of the Legendre squares, with arbitrary linear multipliers. -/
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


theorem kernel_add (s t : Support) (x y : V) :
    (s.add t).kernel x y = s.kernel x y + t.kernel x y := rfl

theorem kernel_atom (m : ℕ) (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (w : ℝ → ℝ) (x y : V) :
    (atom m f d hd w).kernel x y = d * (f (x 0) * f (y 0) * phase m x y) := rfl

def order1 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((atom 0 amp1m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp1m1 (a * 1) (by positivity) (w 1)))

theorem order1_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order1 a ha w).kernel x y = a * p1 ⟪x,y⟫ := by
  simp only [order1, kernel_add, kernel_atom, expand1 hx hy]
  ring

def order2 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((atom 0 amp2m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp2m1 (a * (1/3)) (by positivity) (w 1)).add
      (atom 2 amp2m2 (a * (1/12)) (by positivity) (w 2))))

theorem order2_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order2 a ha w).kernel x y = a * p2 ⟪x,y⟫ := by
  simp only [order2, kernel_add, kernel_atom, expand2 hx hy]
  ring

def order3 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp3m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp3m1 (a * (1/6)) (by positivity) (w 1))).add
      ((atom 2 amp3m2 (a * (1/60)) (by positivity) (w 2)).add
      (atom 3 amp3m3 (a * (1/360)) (by positivity) (w 3))))

theorem order3_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order3 a ha w).kernel x y = a * p3 ⟪x,y⟫ := by
  simp only [order3, kernel_add, kernel_atom, expand3 hx hy]
  ring

def order4 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp4m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp4m1 (a * (1/10)) (by positivity) (w 1))).add
      ((atom 2 amp4m2 (a * (1/180)) (by positivity) (w 2)).add
      ((atom 3 amp4m3 (a * (1/2520)) (by positivity) (w 3)).add
      (atom 4 amp4m4 (a * (1/20160)) (by positivity) (w 4)))))

theorem order4_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order4 a ha w).kernel x y = a * p4 ⟪x,y⟫ := by
  simp only [order4, kernel_add, kernel_atom, expand4 hx hy]
  ring

def order5 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp5m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp5m1 (a * (1/15)) (by positivity) (w 1)).add
      (atom 2 amp5m2 (a * (1/420)) (by positivity) (w 2)))).add
      ((atom 3 amp5m3 (a * (1/10080)) (by positivity) (w 3)).add
      ((atom 4 amp5m4 (a * (1/181440)) (by positivity) (w 4)).add
      (atom 5 amp5m5 (a * (1/1814400)) (by positivity) (w 5)))))

theorem order5_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order5 a ha w).kernel x y = a * p5 ⟪x,y⟫ := by
  simp only [order5, kernel_add, kernel_atom, expand5 hx hy]
  ring

def order6 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp6m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp6m1 (a * (1/21)) (by positivity) (w 1)).add
      (atom 2 amp6m2 (a * (1/840)) (by positivity) (w 2)))).add
      (((atom 3 amp6m3 (a * (1/30240)) (by positivity) (w 3)).add
      (atom 4 amp6m4 (a * (1/907200)) (by positivity) (w 4))).add
      ((atom 5 amp6m5 (a * (1/19958400)) (by positivity) (w 5)).add
      (atom 6 amp6m6 (a * (1/239500800)) (by positivity) (w 6)))))

theorem order6_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order6 a ha w).kernel x y = a * p6 ⟪x,y⟫ := by
  simp only [order6, kernel_add, kernel_atom, expand6 hx hy]
  ring

def order7 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp7m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp7m1 (a * (1/28)) (by positivity) (w 1))).add
      ((atom 2 amp7m2 (a * (1/1512)) (by positivity) (w 2)).add
      (atom 3 amp7m3 (a * (1/75600)) (by positivity) (w 3)))).add
      (((atom 4 amp7m4 (a * (1/3326400)) (by positivity) (w 4)).add
      (atom 5 amp7m5 (a * (1/119750400)) (by positivity) (w 5))).add
      ((atom 6 amp7m6 (a * (1/3113510400)) (by positivity) (w 6)).add
      (atom 7 amp7m7 (a * (1/43589145600)) (by positivity) (w 7)))))

theorem order7_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order7 a ha w).kernel x y = a * p7 ⟪x,y⟫ := by
  simp only [order7, kernel_add, kernel_atom, expand7 hx hy]
  ring

def order9 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp9m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp9m1 (a * (1/45)) (by positivity) (w 1))).add
      ((atom 2 amp9m2 (a * (1/3960)) (by positivity) (w 2)).add
      ((atom 3 amp9m3 (a * (1/332640)) (by positivity) (w 3)).add
      (atom 4 amp9m4 (a * (1/25945920)) (by positivity) (w 4))))).add
      (((atom 5 amp9m5 (a * (1/1816214400)) (by positivity) (w 5)).add
      (atom 6 amp9m6 (a * (1/108972864000)) (by positivity) (w 6))).add
      ((atom 7 amp9m7 (a * (1/5230697472000)) (by positivity) (w 7)).add
      ((atom 8 amp9m8 (a * (1/177843714048000)) (by positivity) (w 8)).add
      (atom 9 amp9m9 (a * (1/3201186852864000)) (by positivity) (w 9))))))

theorem order9_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order9 a ha w).kernel x y = a * p9 ⟪x,y⟫ := by
  simp only [order9, kernel_add, kernel_atom, expand9 hx hy]
  ring

def order10 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp10m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp10m1 (a * (1/55)) (by positivity) (w 1))).add
      ((atom 2 amp10m2 (a * (1/5940)) (by positivity) (w 2)).add
      ((atom 3 amp10m3 (a * (1/617760)) (by positivity) (w 3)).add
      (atom 4 amp10m4 (a * (1/60540480)) (by positivity) (w 4))))).add
      (((atom 5 amp10m5 (a * (1/5448643200)) (by positivity) (w 5)).add
      ((atom 6 amp10m6 (a * (1/435891456000)) (by positivity) (w 6)).add
      (atom 7 amp10m7 (a * (1/29640619008000)) (by positivity) (w 7)))).add
      ((atom 8 amp10m8 (a * (1/1600593426432000)) (by positivity) (w 8)).add
      ((atom 9 amp10m9 (a * (1/60822550204416000)) (by positivity) (w 9)).add
      (atom 10 amp10m10 (a * (1/1216451004088320000)) (by positivity) (w 10))))))

theorem order10_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order10 a ha w).kernel x y = a * p10 ⟪x,y⟫ := by
  simp only [order10, kernel_add, kernel_atom, expand10 hx hy]
  ring

def order11 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp11m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp11m1 (a * (1/66)) (by positivity) (w 1)).add
      (atom 2 amp11m2 (a * (1/8580)) (by positivity) (w 2)))).add
      ((atom 3 amp11m3 (a * (1/1081080)) (by positivity) (w 3)).add
      ((atom 4 amp11m4 (a * (1/129729600)) (by positivity) (w 4)).add
      (atom 5 amp11m5 (a * (1/14529715200)) (by positivity) (w 5))))).add
      (((atom 6 amp11m6 (a * (1/1482030950400)) (by positivity) (w 6)).add
      ((atom 7 amp11m7 (a * (1/133382785536000)) (by positivity) (w 7)).add
      (atom 8 amp11m8 (a * (1/10137091700736000)) (by positivity) (w 8)))).add
      ((atom 9 amp11m9 (a * (1/608225502044160000)) (by positivity) (w 9)).add
      ((atom 10 amp11m10 (a * (1/25545471085854720000)) (by positivity) (w 10)).add
      (atom 11 amp11m11 (a * (1/562000363888803840000)) (by positivity) (w 11))))))

theorem order11_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order11 a ha w).kernel x y = a * p11 ⟪x,y⟫ := by
  simp only [order11, kernel_add, kernel_atom, expand11 hx hy]
  ring

end T20.Separation
