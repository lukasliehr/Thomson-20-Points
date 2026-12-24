import T20.GeometryStrongReduction
namespace T20.ShortArc
noncomputable section

/-- The squared residual of a U + b V - h X after orthogonal projection off Z. -/
def residual (a b h t w q u v x : ℝ) :=
  a^2 + b^2 + h^2 + 2*a*b*t - 2*a*h*w - 2*b*h*q - (a*u+b*v-h*x)^2

def minors (A B C R S F : ℝ) : Prop :=
  0 < A ∧ 0 < A*B-C^2 ∧
    0 < (A*B-C^2)*F - B*R^2 - A*S^2 + 2*C*R*S

def corner (t w q u v x : ℝ) : Prop :=
  minors (1-u^2) (1-v^2) (t-u*v) (u*x-w) (v*x-q) (1-x^2)

theorem positive {A B C R S F : ℝ} (good : minors A B C R S F)
    (a b h : ℝ) (nz : 0 < b+h) :
    0 < A*a^2+B*b^2+F*h^2+2*C*a*b+2*R*a*h+2*S*b*h := by
  obtain ⟨p,d,e⟩ := good
  apply pos_of_mul_pos_right _ (mul_pos p d).le
  have id : A*(A*B-C^2)*(A*a^2+B*b^2+F*h^2+2*C*a*b+2*R*a*h+2*S*b*h) =
      (A*B-C^2)*(A*a+C*b+R*h)^2 + ((A*B-C^2)*b+(A*S-C*R)*h)^2 +
      A*((A*B-C^2)*F-B*R^2-A*S^2+2*C*R*S)*h^2 := by ring
  rw [id]
  have n := mul_nonneg d.le (sq_nonneg (A*a+C*b+R*h))
  by_cases z : h=0
  · rw [z,add_zero] at nz
    have s : 0 < ((A*B-C^2)*b+(A*S-C*R)*h)^2 := by
      rw [z,mul_zero,add_zero]
      exact pow_pos (mul_pos d nz) 2
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos n s)
      (mul_nonneg (mul_pos p e).le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (add_nonneg n (sq_nonneg _))
      (mul_pos (mul_pos p e) (sq_pos_of_ne_zero z))

theorem corner.pos {t w q u v x : ℝ} (good : corner t w q u v x)
    (a b h : ℝ) (nz : 0 < b+h) : 0 < residual a b h t w q u v x := by
  unfold residual
  linarith only [positive good a b h nz]

#print axioms corner.pos
end
end T20.ShortArc
