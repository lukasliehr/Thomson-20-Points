import T20.Interpolation
namespace T20.Interpolation
noncomputable section
open GridSupport Set

structure Segment where
  lo : ℝ
  hi : ℝ
  t : ℝ
  order : lo ≤ hi
  unit : t ∈ Icc 0 1

namespace Segment
def atT (I : Segment) := lerp I.t I.lo I.hi
def avg (I : Segment) (f : ℝ → ℝ) := lerp I.t (f I.lo) (f I.hi)
def slack (I : Segment) (M : ℝ) := M*(I.hi-I.lo)^2/8
theorem mem (I : Segment) : I.atT ∈ Icc I.lo I.hi := by
  obtain ⟨a,b,t,hab,ht⟩ := I
  change a ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ b
  constructor <;> nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hab),mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]
theorem avg_bound (I : Segment) {f g : ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ Icc I.lo I.hi, f x ≤ g x+c) : I.avg f ≤ I.avg g+c := by
  have l := mul_le_mul_of_nonneg_left (h I.lo (left_mem_Icc.mpr I.order)) (sub_nonneg.mpr I.unit.2)
  have u := mul_le_mul_of_nonneg_left (h I.hi (right_mem_Icc.mpr I.order)) I.unit.1
  unfold avg lerp
  nlinarith only [l,u]
/-- One directional second derivative on the whole closed interval. -/
def LowerCurvature (I : Segment) (f : ℝ → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∃ f₁ f₂ : ℝ → ℝ, (∀ x ∈ Icc I.lo I.hi, HasDerivAt f (f₁ x) x) ∧
    (∀ x ∈ Icc I.lo I.hi, HasDerivAt f₁ (f₂ x) x) ∧ ∀ x ∈ Icc I.lo I.hi, -M ≤ f₂ x
theorem ofCurvature {I : Segment} {f : ℝ → ℝ} {M : ℝ} (h : I.LowerCurvature f M) :
    f I.atT ≤ I.avg f + I.slack M := by
  obtain ⟨hm,f₁,f₂,h₁,h₂,b⟩ := h
  exact upper_error f f₁ f₂ I.order I.unit hm h₁ h₂ b
end Segment

def vertexValues (f : ℝ → ℝ → ℝ → ℝ) (X Y Z : Segment) (c : Fin 8) : ℝ :=
  let p := corner X.lo X.hi Y.lo Y.hi Z.lo Z.hi c
  f p.1 p.2.1 p.2.2

theorem nested_mean (X Y Z : Segment) (f : ℝ → ℝ → ℝ → ℝ) :
    X.avg (fun x => Y.avg (fun y => Z.avg (f x y))) =
    FaceCell.mean (weight X.t Y.t Z.t) (vertexValues f X Y Z) := by
  unfold FaceCell.mean
  rw [show (∑ c, weight X.t Y.t Z.t c * vertexValues f X Y Z c) =
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 0 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 1 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 2 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 3 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 4 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 5 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 6 +
    (fun c => weight X.t Y.t Z.t c * vertexValues f X Y Z c) 7 from
    (fun (g : Fin 8 → ℝ) => (show ∑ c, g c = g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7 by simp [Fin.sum_univ_succ,← add_assoc])) _]
  dsimp [vertexValues,corner,weight,Segment.avg,lerp, Nat.testBit]
  ring

theorem cube_upper (X Y Z : Segment) (f : ℝ → ℝ → ℝ → ℝ) {a b c : ℝ}
    (hx : ∀ y ∈ Icc Y.lo Y.hi, ∀ z ∈ Icc Z.lo Z.hi, X.LowerCurvature (fun x => f x y z) a)
    (hy : ∀ x ∈ Icc X.lo X.hi, ∀ z ∈ Icc Z.lo Z.hi, Y.LowerCurvature (fun y => f x y z) b)
    (hz : ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc Y.lo Y.hi, Z.LowerCurvature (f x y) c) :
    f X.atT Y.atT Z.atT ≤ FaceCell.mean (weight X.t Y.t Z.t) (vertexValues f X Y Z)
      + (X.slack a + Y.slack b + Z.slack c) := by
  rw [← nested_mean]
  have h₀ := Segment.ofCurvature (hx Y.atT Y.mem Z.atT Z.mem)
  have h₁ := X.avg_bound (f:=fun x => f x Y.atT Z.atT) (g:=fun x => Y.avg (fun y => f x y Z.atT))
    (fun x h => Segment.ofCurvature (hy x h Z.atT Z.mem))
  have h₂ := X.avg_bound (f:=fun x => Y.avg (fun y => f x y Z.atT))
    (g:=fun x => Y.avg (fun y => Z.avg (f x y))) (fun x h =>
      Y.avg_bound (f:=fun y => f x y Z.atT) (g:=fun y => Z.avg (f x y))
      (fun y k => Segment.ofCurvature (hz x h y k)))
  linarith only [h₀,h₁,h₂]
#print axioms cube_upper
end
end T20.Interpolation
