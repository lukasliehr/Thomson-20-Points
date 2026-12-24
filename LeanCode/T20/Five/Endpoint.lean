import T20.GlobalCases
import T20.Five.Axis
namespace T20.Five
open scoped RealInnerProductSpace
open CaseGeometry ArcPath
noncomputable section

theorem level_range {x y : V} (h : ⟪x,y⟫∈Set.Icc (0.355:ℝ) 0.445) :
    level x y∈Set.Icc (0.6775:ℝ) 0.7225 := by
  unfold level;constructor <;> linarith only [h.1,h.2]

theorem endpoint {Y : Config} (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    {i j k : Label} (ij : i≠j) (ik : i≠k) (jk : j≠k) (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445)
    (hi : level (Y i) (Y j) ≤ ⟪mid (Y i) (Y j),Y k⟫) :
    0.365≤|⟪axis (Y i) (Y j),Y k⟫| ∧
    ⟪mid (Y i) (Y j),Y k⟫-level (Y i) (Y j) ≤ 0.24*|⟪axis (Y i) (Y j),Y k⟫| := by
  have mean : ⟪mid (Y i) (Y j),Y k⟫≤0.765 := by
    have g : (⟪Y k,Y i⟫+⟪Y k,Y j⟫)/2<0.765 :=
      Valence.twoSpokes_le_of_valid Valence.twoValid hy hs hu ik.symm jk.symm ij
    rw [mid,real_inner_smul_left,inner_add_left,real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)]
    linarith only [g]
  have k1 : ⟪Y i,Y k⟫≤0.778 := (Separation.cap0778 hy hs hu i k ik).le
  have k2 : ⟪Y j,Y k⟫≤0.778 := (Separation.cap0778 hy hs hu j k jk).le
  have v : |(⟪Y i,Y k⟫-⟪Y j,Y k⟫)/2|≤0.778-⟪mid (Y i) (Y j),Y k⟫ := by
    rw [mid,real_inner_smul_left,inner_add_left,abs_le]
    constructor <;> linarith only [k1,k2]
  have a := level_range (x:=Y i) (y:=Y j) h
  have e := normal_floor a hi mean v (normal_gram (hy.2 _) (hy.2 _) (hy.2 _) h)
  exact ⟨e,by linarith only [a.1,mean,e]⟩

theorem reach {p a b x y g k : ℝ} (ha : 0<a) (hb : 0<b) (ab : a+b=1)
    (main : p ≤ a*x+b*y) (cross : a*g+b*k=0)
    (left : p≤x → 0.365≤|g| ∧ x-p≤0.24*|g|)
    (right : p≤y → 0.365≤|k| ∧ y-p≤0.24*|k|) :
    g≠0 ∧ |p-x|≤0.24*|g| := by
  rcases le_total p x with h|h
  · obtain ⟨lo,hi⟩ := left h
    exact ⟨abs_pos.mp (by linarith),by rw [abs_of_nonpos (sub_nonpos.mpr h)];linarith⟩
  · have q : p≤y := le_of_mul_le_mul_left
      (by linarith only [main,mul_le_mul_of_nonneg_left h ha.le,congrArg (·*p) ab]) hb
    obtain ⟨lo,hi⟩ := right q
    have eq : a*|g|=b*|k| := by
      rw [←abs_of_pos ha,←abs_mul,eq_neg_of_add_eq_zero_left cross,abs_neg,abs_mul,abs_of_pos hb]
    refine ⟨abs_pos.mp (pos_of_mul_pos_right (eq.symm ▸ mul_pos hb (by linarith only [lo])) ha.le),?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_of_mul_le_mul_left _ ha
    linarith only [eq,main,congrArg (·*p) ab,mul_le_mul_of_nonneg_left hi hb.le]

#print axioms reach
end
end T20.Five
