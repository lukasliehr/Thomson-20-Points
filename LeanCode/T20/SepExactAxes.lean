import T20.SepExpressions
import T20.SepBridge

open T20.Separation.Poly
noncomputable section
namespace T20.Separation.Exact

theorem x_eq (u v z : ℝ) : x.value u v z = u := by simp [x,Expr.v_var]
theorem y_eq (u v z : ℝ) : y.value u v z = v := by simp [y,Expr.v_var]
theorem t_eq (u v z : ℝ) : t.value u v z = z := by simp [t,Expr.v_var]

theorem A_eq (u v z : ℝ) : A.value u v z = axisA (pairT u) (pairT v) := by
  simp only [A,Expr.v_lit,Expr.v_add,Expr.v_neg,Expr.value_pow,x_eq,y_eq,axisA,pairT]
  ring
theorem B_eq (u v z : ℝ) : B.value u v z = axisB (pairT u) (pairT v) := by
  simp only [B,Expr.v_add,Expr.v_neg,Expr.value_pow,x_eq,y_eq,axisB,pairT]
  ring
theorem P_eq (u v z : ℝ) : P.value u v z = 1+z := by
  simp [P,Expr.v_lit,Expr.v_add,t_eq]
theorem Q_eq (u v z : ℝ) : Q.value u v z = 1-z := by
  simp [Q,Expr.v_lit,Expr.v_add,Expr.v_neg,t_eq,sub_eq_add_neg]
theorem X_eq (u v z : ℝ) :
    X.value u v z = azX (axisB (pairT u) (pairT v)) (1+z) := by
  rw [X,Expr.v_mul,Expr.value_pow,P_eq,B_eq,azX]
theorem W_eq (u v z : ℝ) :
    W.value u v z = azW (axisA (pairT u) (pairT v)) (1+z) (1-z) := by
  simp [W,Expr.v_mul,Expr.v_add,Expr.v_neg,Expr.v_lit,Expr.value_pow,P_eq,Q_eq,A_eq,azW,sub_eq_add_neg]
end T20.Separation.Exact
