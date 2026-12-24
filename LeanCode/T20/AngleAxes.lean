import T20.AngleDetInterior
namespace T20.AngleCells
noncomputable section
open CertRange Interpolation AngleCurvature SphericalAngle
structure Bounded (I : Segment) (f : ℝ → ℝ) (r : R) : Prop where
  cert : ∃ f₁ f₂ : ℝ → ℝ, (∀ x ∈ Set.Icc I.lo I.hi, HasDerivAt f (f₁ x) x) ∧
    (∀ x ∈ Set.Icc I.lo I.hi, HasDerivAt f₁ (f₂ x) x) ∧
    (∀ x ∈ Set.Icc I.lo I.hi, r.Holds (f₂ x))

def segFor (r : R) {s : ℝ} (ord : r.lo ≤ r.hi) (hs : s ∈ Set.Icc (0:ℝ) 1) : Segment :=
  ⟨r.lo,r.hi,s,(Rat.cast_le (K:=ℝ)).mpr ord,hs⟩

theorem Bounded.pos {I f r} (h : Bounded I f r) : I.LowerCurvature f (cost true r : ℝ) := by
  obtain ⟨f₁,f₂,h₁,h₂,k⟩ := h.cert
  have hm : (0:ℚ) ≤ cost true r := le_max_left _ _
  refine ⟨Rat.cast_nonneg.mpr hm, f₁,f₂,h₁,h₂,fun x hx => ?_⟩
  have ht : (-r.lo:ℚ) ≤ cost true r := le_max_right _ _
  have l := (k x hx).1
  have hh := (Rat.cast_le (K:=ℝ)).mpr ht
  push_cast at hh
  linarith

theorem Bounded.neg {I f r} (h : Bounded I f r) : I.LowerCurvature (fun x => -f x) (cost false r : ℝ) := by
  obtain ⟨f₁,f₂,h₁,h₂,k⟩ := h.cert
  have hm : (0:ℚ) ≤ cost false r := le_max_left _ _
  refine ⟨Rat.cast_nonneg.mpr hm, (fun x => -f₁ x),(fun x => -f₂ x),
    fun x hx => (h₁ x hx).fun_neg,fun x hx => (h₂ x hx).fun_neg,fun x hx => neg_le_neg ?_⟩
  have ht : r.hi ≤ cost false r := le_max_right _ _
  exact (k x hx).2.trans ((Rat.cast_le (K:=ℝ)).mpr ht)

def regular (v : R) := 0 ≤ v.lo ∧ v.lo ≤ v.hi ∧ v.hi < 1
private theorem compPos {v : R} (h : regular v) {x : ℝ} (k : v.Holds x) : 0<1-x^2 := by
  have x0 := ((Rat.cast_nonneg (K:=ℝ)).mpr h.1).trans k.1
  have x1 : x<1 := k.2.trans_lt (by exact_mod_cast h.2.2)
  nlinarith only [mul_pos (sub_pos.mpr x1) (by linarith only [x0] : 0<1+x)]
private theorem det_sw (x y z : ℝ) : det x z y = det x y z := by unfold det; ring

theorem alongX {u v w : R} {r : ℚ} {s y z : ℝ} (a : regular u) (b : regular v) (c : regular w)
    (h : detPass u v w r) (hs : s ∈ Set.Icc (0:ℝ) 1) (hy : v.Holds y) (hz : w.Holds z) :
    Bounded (segFor u a.2.1 hs) (fun x => angle x y z) (primaryBound u v w ⟨0,r⟩) := by
  refine ⟨fun x => -(1/Real.sqrt (det x y z)),fun x => (y*z-x)/(Real.sqrt (det x y z))^3,?_,?_,?_⟩
  · exact fun x hx => primary (compPos b hy) (compPos c hz) (det_bounds h hx hy hz).1
  · exact fun x hx => primary₂ (det_bounds h hx hy hz).1
  · exact fun x hx => primary_sound hx hy hz (det_bounds h hx hy hz).2

def sideD (x y z : ℝ) := (2*y*z-x*(1+y^2))/((1-y^2)^2*Real.sqrt (det x y z)) +
  (z-x*y)*(y-x*z)/((1-y^2)*(Real.sqrt (det x y z))^3)

theorem alongY {u v w : R} {r : ℚ} {t x z : ℝ} (_a : regular u) (b : regular v) (c : regular w)
    (h : detPass u v w r) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : u.Holds x) (hz : w.Holds z) :
    Bounded (segFor v b.2.1 ht) (fun y => angle x y z) (secondBound u v w ⟨0,r⟩) := by
  refine ⟨fun y => (z-x*y)/((1-y^2)*Real.sqrt (det x y z)),fun y => sideD x y z,?_,?_,?_⟩
  · exact fun y hy => secondary (compPos b hy) (compPos c hz) (det_bounds h hx hy hz).1
  · exact fun y hy => secondary₂ (compPos b hy) (det_bounds h hx hy hz).1
  · exact fun y hy => second_sound hx hy hz (det_bounds h hx hy hz).2 b.1 b.2.2

theorem alongZ {u v w : R} {r : ℚ} {t x y : ℝ} (_a : regular u) (b : regular v) (c : regular w)
    (h : detPass u v w r) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : u.Holds x) (hy : v.Holds y) :
    Bounded (segFor w c.2.1 ht) (fun z => angle x y z) (secondBound u w v ⟨0,r⟩) := by
  have es : (fun z => angle x y z)=(fun z => angle x z y) := funext fun _ => swap _ _ _
  rw [es]
  refine ⟨fun z => (y-x*z)/((1-z^2)*Real.sqrt (det x z y)),fun z => sideD x z y,?_,?_,?_⟩
  · intro z hz
    apply secondary (compPos c hz) (compPos b hy)
    rw [det_sw]; exact (det_bounds h hx hy hz).1
  · intro z hz
    apply secondary₂ (compPos c hz)
    rw [det_sw]; exact (det_bounds h hx hy hz).1
  · intro z hz
    apply second_sound hx hz hy _ c.1 c.2.2
    rw [det_sw]; exact (det_bounds h hx hy hz).2
#print axioms alongZ
end
end T20.AngleCells
