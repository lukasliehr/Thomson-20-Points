import T20.ShortArc.Quadratic
namespace T20.ShortArc
noncomputable section

variable {a b h t w q u v x : ℝ}

theorem lower {T W Q : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (nh : 0 ≤ h)
    (ht : T ≤ t) (hw : w ≤ W) (hq : q ≤ Q) :
    residual a b h T W Q u v x ≤ residual a b h t w q u v x := by
  unfold residual
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg na nb),
    mul_le_mul_of_nonneg_left hw (mul_nonneg na nh),
    mul_le_mul_of_nonneg_left hq (mul_nonneg nb nh)]

theorem between {l m r U V X : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (nh : 0 ≤ h)
    (hu : u ∈ Set.Icc l U) (hv : v ∈ Set.Icc m V) (hx : x ∈ Set.Icc r X)
    (left : 0 < residual a b h t w q l m X)
    (right : 0 < residual a b h t w q U V r) :
    0 < residual a b h t w q u v x := by
  have lo : a*l+b*m-h*X ≤ a*u+b*v-h*x :=
    sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hu.1 na)
      (mul_le_mul_of_nonneg_left hv.1 nb)) (mul_le_mul_of_nonneg_left hx.2 nh)
  have hi : a*u+b*v-h*x ≤ a*U+b*V-h*r :=
    sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hu.2 na)
      (mul_le_mul_of_nonneg_left hv.2 nb)) (mul_le_mul_of_nonneg_left hx.1 nh)
  unfold residual at *
  rcases le_total 0 (a*u+b*v-h*x) with z|z
  · linarith only [right,mul_self_le_mul_self z hi]
  · linarith only [left,mul_self_le_mul_self (neg_nonneg.mpr z) (neg_le_neg lo)]

/-- On this band the lower bound for a side is affine in the larger missing product. -/
def floorSide (p : ℝ) := 0.533 + 3*(p-0.435)

theorem vary {p : ℝ} (hp : p ∈ Set.Icc (0.435:ℝ) 0.445)
    (left : 0 < residual a b h t w 0.435 0.435 v (floorSide 0.435))
    (right : 0 < residual a b h t w 0.445 0.445 v (floorSide 0.445)) :
    0 < residual a b h t w p p v (floorSide p) := by
  have pos : 0 < (0.445-p)*residual a b h t w 0.435 0.435 v (floorSide 0.435) +
      (p-0.435)*residual a b h t w 0.445 0.445 v (floorSide 0.445) := by
    rcases lt_or_eq_of_le hp.2 with lt|eq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) left)
        (mul_nonneg (sub_nonneg.mpr hp.1) right.le)
    · rw [eq,sub_self,zero_mul,zero_add]
      exact mul_pos (by norm_num) right
  unfold residual floorSide at pos ⊢
  linarith only [pos,mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2))
    (sq_nonneg (a-3*h))]

#print axioms vary
#print axioms between
end
end T20.ShortArc
