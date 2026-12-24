import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace T20.TwoFace

/-- Homogeneous quartic Bernstein expression. Coefficients include their binomial factors. -/
private def quartic (s t a b c d e : ℝ) : ℝ :=
  a*s^4 + b*s^3*t + c*s^2*t^2 + d*s*t^3 + e*t^4

private theorem quartic_nonneg {s t a b c d e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ quartic s t a b c d e := by
  unfold quartic; positivity

/-- The factor remaining in the discriminant after removing the square of x-y. -/
def disc (c d x y : ℝ) : ℝ :=
  8*d*x*y*(1-2*c*x*y)*(x+y)^2 - (x-y)^2

-- Four exact rectangular certificates.

private theorem disc_base (x y : ℝ) (xl : (471/1000 : ℝ) ≤ x) (xh : x ≤ (853/1000 : ℝ))
    (yl : (471/1000 : ℝ) ≤ y) (yh : y ≤ (853/1000 : ℝ)) :
    0 ≤ disc (1/3 : ℝ) (1/16 : ℝ) x y := by
  let v := quartic ((853/1000 : ℝ)-x) (x-(471/1000 : ℝ))
      (quartic ((853/1000 : ℝ)-y) (y-(471/1000 : ℝ)) 62902587556373679 344788843562206470 584865750279075243 388084289292697620 83923834783984764)
      (quartic ((853/1000 : ℝ)-y) (y-(471/1000 : ℝ)) 344788843562206470 2079665885674267422 3901335203111828766 2938715737101782802 765618122379030636)
      (quartic ((853/1000 : ℝ)-y) (y-(471/1000 : ℝ)) 584865750279075243 3901335203111828766 7801076013731531238 6209040381120637470 1710824400845366867)
      (quartic ((853/1000 : ℝ)-y) (y-(471/1000 : ℝ)) 388084289292697620 2938715737101782802 6209040381120637470 5112352028445895486 1441918776608428862)
      (quartic ((853/1000 : ℝ)-y) (y-(471/1000 : ℝ)) 83923834783984764 765618122379030636 1710824400845366867 1441918776608428862 408915270721172471)
  have hv : 0 ≤ v := by
    dsimp only [v]
    apply quartic_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr xl) <;>
      apply quartic_nonneg (sub_nonneg.mpr yh) (sub_nonneg.mpr yl) <;> norm_num
  calc
    0 ≤ v / (5313591856956648963/15625 : ℝ) := div_nonneg hv (by norm_num)
    _ = _ := by unfold v disc quartic; ring

private theorem disc_floor296 (x y : ℝ) (xl : (471/1000 : ℝ) ≤ x) (xh : x ≤ (21/25 : ℝ))
    (yl : (471/1000 : ℝ) ≤ y) (yh : y ≤ (21/25 : ℝ)) :
    0 ≤ disc (17/25 : ℝ) (7/125 : ℝ) x y := by
  let v := quartic ((21/25 : ℝ)-x) (x-(471/1000 : ℝ))
      (quartic ((21/25 : ℝ)-y) (y-(471/1000 : ℝ)) 12027943418549871204 62886760877370519684 92747472979270949001 43268744395656524880 890654757264129600)
      (quartic ((21/25 : ℝ)-y) (y-(471/1000 : ℝ)) 62886760877370519684 373725303472831063122 642128699151139179600 402687917390272226400 68673140330890464000)
      (quartic ((21/25 : ℝ)-y) (y-(471/1000 : ℝ)) 92747472979270949001 642128699151139179600 1195753661015559624000 806521009955966496000 154610914691213280000)
      (quartic ((21/25 : ℝ)-y) (y-(471/1000 : ℝ)) 43268744395656524880 402687917390272226400 806521009955966496000 547383296599986240000 95422263835852800000)
      (quartic ((21/25 : ℝ)-y) (y-(471/1000 : ℝ)) 890654757264129600 68673140330890464000 154610914691213280000 95422263835852800000 7037112950784000000)
  have hv : 0 ≤ v := by
    dsimp only [v]
    apply quartic_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr xl) <;>
      apply quartic_nonneg (sub_nonneg.mpr yh) (sub_nonneg.mpr yl) <;> norm_num
  calc
    0 ≤ v / (343724848543832762241/5120 : ℝ) := div_nonneg hv (by norm_num)
    _ = _ := by unfold v disc quartic; ring

private theorem disc_floor420 (x y : ℝ) (xl : (471/1000 : ℝ) ≤ x) (xh : x ≤ (381/500 : ℝ))
    (yl : (471/1000 : ℝ) ≤ y) (yh : y ≤ (381/500 : ℝ)) :
    0 ≤ disc (21/25 : ℝ) (13/250 : ℝ) x y := by
  let v := quartic ((381/500 : ℝ)-x) (x-(471/1000 : ℝ))
      (quartic ((381/500 : ℝ)-y) (y-(471/1000 : ℝ)) 20066757481932057468 97697091781710259956 140085357381703397871 65015014706674772868 2125705036832941212)
      (quartic ((381/500 : ℝ)-y) (y-(471/1000 : ℝ)) 97697091781710259956 530720953205350601358 864861973899466415940 514108891182733768296 79996997972719954800)
      (quartic ((381/500 : ℝ)-y) (y-(471/1000 : ℝ)) 140085357381703397871 864861973899466415940 1515652946445043510344 965645264260907334288 170387536069058487984)
      (quartic ((381/500 : ℝ)-y) (y-(471/1000 : ℝ)) 65015014706674772868 514108891182733768296 965645264260907334288 619255963529761491936 99025975066673116800)
      (quartic ((381/500 : ℝ)-y) (y-(471/1000 : ℝ)) 2125705036832941212 79996997972719954800 170387536069058487984 99025975066673116800 5373035373558857472)
  have hv : 0 ≤ v := by
    dsimp only [v]
    apply quartic_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr xl) <;>
      apply quartic_nonneg (sub_nonneg.mpr yh) (sub_nonneg.mpr yl) <;> norm_num
  calc
    0 ≤ v / (51421401812707241121/2560 : ℝ) := div_nonneg hv (by norm_num)
    _ = _ := by unfold v disc quartic; ring

private theorem disc_floor490 (x y : ℝ) (xl : (471/1000 : ℝ) ≤ x) (xh : x ≤ (143/200 : ℝ))
    (yl : (471/1000 : ℝ) ≤ y) (yh : y ≤ (143/200 : ℝ)) :
    0 ≤ disc (19/20 : ℝ) (6/125 : ℝ) x y := by
  let v := quartic ((143/200 : ℝ)-x) (x-(471/1000 : ℝ))
      (quartic ((143/200 : ℝ)-y) (y-(471/1000 : ℝ)) 854102165617799703 3978957458427269688 5601952021243973482 2604979019467309160 116677184654756575)
      (quartic ((143/200 : ℝ)-y) (y-(471/1000 : ℝ)) 3978957458427269688 20458869407424495304 32285441091835562200 18665971079693919800 2804011974374198000)
      (quartic ((143/200 : ℝ)-y) (y-(471/1000 : ℝ)) 5601952021243973482 32285441091835562200 54571203008504680500 33774212856654397000 5781432528354741250)
      (quartic ((143/200 : ℝ)-y) (y-(471/1000 : ℝ)) 2604979019467309160 18665971079693919800 33774212856654397000 21143611235424805000 3344727120155850000)
      (quartic ((143/200 : ℝ)-y) (y-(471/1000 : ℝ)) 116677184654756575 2804011974374198000 5781432528354741250 3344727120155850000 224807596962609375)
  have hv : 0 ≤ v := by
    dsimp only [v]
    apply quartic_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr xl) <;>
      apply quartic_nonneg (sub_nonneg.mpr yh) (sub_nonneg.mpr yl) <;> norm_num
  calc
    0 ≤ v / (6134634015912992/25 : ℝ) := div_nonneg hv (by norm_num)
    _ = _ := by unfold v disc quartic; ring

/-- Completing the square converts the discriminant certificate into a bound for
every edge product, including a flat shared diagonal. -/
theorem square_bound (c d x y w : ℝ) (ha : 0 < 1-2*c*x*y) (hd : 0 ≤ disc c d x y) :
    0 ≤ (1-2*c*x*y)*w^2 - (x-y)^2*w + 2*d*x*y*(x^2-y^2)^2 := by
  have h : 0 ≤ (2*(1-2*c*x*y)*w - (x-y)^2)^2 + (x-y)^2 * disc c d x y :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hd)
  have he : (2*(1-2*c*x*y)*w - (x-y)^2)^2 + (x-y)^2 * disc c d x y =
      (4*(1-2*c*x*y))*((1-2*c*x*y)*w^2 - (x-y)^2*w + 2*d*x*y*(x^2-y^2)^2) := by
    unfold disc; ring
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by linarith : 0 < 4*(1-2*c*x*y))

/-- Signed face contribution in the original dot-product coordinates. -/
noncomputable def chi (p u v : ℝ) : ℝ :=
  (1+p-u-v)/(2*Real.sqrt (1-u)*Real.sqrt (1-v))
def phi (c d p u v : ℝ) : ℝ :=
  (1+p-u-v) - c*(1+p-u-v)^2 + d*(u-v)^2

private theorem faceBound {c d L H : ℝ}
    (hl : 0 < (471/1000 : ℝ)) (hbase : (471/1000 : ℝ)^2 ≤ 1-0.778)
    (hupp : 1-L ≤ H^2) (hH : 0 < H) (hc : 0 ≤ c) (hcap : 2*c*H^2 < 1)
    (cert : ∀ x y : ℝ, 471/1000 ≤ x → x ≤ H → 471/1000 ≤ y → y ≤ H → 0 ≤ disc c d x y)
    (p u v : ℝ) (hu : L ≤ u) (hu' : u ≤ 0.778) (hv : L ≤ v) (hv' : v ≤ 0.778) :
    (1-p)*chi p u v ≤ phi c d p u v := by
  let x := Real.sqrt (1-u)
  let y := Real.sqrt (1-v)
  have hxs : x^2 = 1-u := Real.sq_sqrt (by linarith)
  have hys : y^2 = 1-v := Real.sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have xl : 471/1000 ≤ x := by nlinarith [sq_nonneg (x - 471/1000)]
  have yl : 471/1000 ≤ y := by nlinarith [sq_nonneg (y - 471/1000)]
  have xh : x ≤ H := by nlinarith
  have yh : y ≤ H := by nlinarith
  have ha : 0 < 1-2*c*x*y := by
    have hxy := mul_le_mul xh yh hy0 hH.le
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hxy)]
  have hq := square_bound c d x y (1+p-u-v) ha (cert x y xl xh yl yh)
  have hn : 0 < 2*x*y := by positivity
  unfold chi phi
  change (1-p)*((1+p-u-v)/(2*x*y)) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ hn]
  linear_combination hq + ((1+p-u-v) - 2*d*x*y*((x^2-y^2) - (u-v))) * (hxs.symm) + ((1+p-u-v) + 2*d*x*y*((x^2-y^2) - (u-v))) * (hys.symm)


theorem base (p u v : ℝ) (hu : (34201/125000 : ℝ) ≤ u) (hu' : u ≤ 0.778)
    (hv : (34201/125000 : ℝ) ≤ v) (hv' : v ≤ 0.778) :
    (1-p)*chi p u v ≤ phi (1/3 : ℝ) (1/16 : ℝ) p u v :=
  faceBound (H := (853/1000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) disc_base p u v hu hu' hv hv'

theorem floor296 (p u v : ℝ) (hu : (37/125 : ℝ) ≤ u) (hu' : u ≤ 0.778)
    (hv : (37/125 : ℝ) ≤ v) (hv' : v ≤ 0.778) :
    (1-p)*chi p u v ≤ phi (17/25 : ℝ) (7/125 : ℝ) p u v :=
  faceBound (H := (21/25 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) disc_floor296 p u v hu hu' hv hv'

theorem floor420 (p u v : ℝ) (hu : (21/50 : ℝ) ≤ u) (hu' : u ≤ 0.778)
    (hv : (21/50 : ℝ) ≤ v) (hv' : v ≤ 0.778) :
    (1-p)*chi p u v ≤ phi (21/25 : ℝ) (13/250 : ℝ) p u v :=
  faceBound (H := (381/500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) disc_floor420 p u v hu hu' hv hv'

theorem floor490 (p u v : ℝ) (hu : (49/100 : ℝ) ≤ u) (hu' : u ≤ 0.778)
    (hv : (49/100 : ℝ) ≤ v) (hv' : v ≤ 0.778) :
    (1-p)*chi p u v ≤ phi (19/20 : ℝ) (6/125 : ℝ) p u v :=
  faceBound (H := (143/200 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) disc_floor490 p u v hu hu' hv hv'

/-- The same nonnegative multiplier multiplies both incident faces. -/
theorem weighted_pair {p u v u' v' c d c' d' weight : ℝ} (hp : p ≤ 1)
    (hw : 0 ≤ weight) (he : 0 ≤ chi p u v + chi p u' v')
    (h₁ : (1-p)*chi p u v ≤ phi c d p u v)
    (h₂ : (1-p)*chi p u' v' ≤ phi c' d' p u' v') :
    0 ≤ weight * (phi c d p u v + phi c' d' p u' v') :=
  mul_nonneg hw (le_trans (mul_nonneg (sub_nonneg.mpr hp) he)
    (by simpa only [mul_add] using add_le_add h₁ h₂))

#print axioms base
#print axioms floor296
#print axioms floor420
#print axioms floor490
#print axioms weighted_pair
end T20.TwoFace
