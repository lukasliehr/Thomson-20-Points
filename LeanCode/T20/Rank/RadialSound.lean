import T20.Rank.RadialCheck
import T20.DihedralDeriv
import T20.HarmonicPrice
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace T20.Rank.Radial
noncomputable section
open Polynomial
def p : Fin 6 → ℝ[X] := ![X, (C (3/2)*X^2-C (1/2)), C (5/2)*X^3-C (3/2)*X,
  C (35/8)*X^4-C (30/8)*X^2+C (3/8), C (63/8)*X^5-C (70/8)*X^3+C (15/8)*X,
  C (231/16)*X^6-C (315/16)*X^4+C (105/16)*X^2-C (5/16)]
theorem p_eval (l : Fin 6) (t : ℝ) : (p l).eval t = Harmonic.leg (l.val+1) t := by
  fin_cases l <;> norm_num [p,Harmonic.leg,CAP.Wsos.qV,CAP.Wsos.qPair,Nat.factorial] <;> ring
theorem ls_value (x : ℤ) (l : Fin 6) : (ls x l.val:ℝ) = (denom:ℝ)*(p l).eval ((x:ℝ)/D) := by
  fin_cases l <;> norm_num [p,ls,D,denom] <;> ring
def curve (l : Fin 6) : Nat := l.val*(l.val+1)*(l.val+2)*(l.val+3)/4
theorem curvature (l : Fin 6) {t : ℝ} (lo : -1≤t) (hi : t≤1) :
    |2*(p l).derivative.derivative.eval t| ≤ (curve l:ℝ) := by
  have sq : t^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+t by linarith only [lo])]
  have sq4 : t^4 ≤ t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr sq)]
  have plus : 0 ≤ 3*t^2+3*t+2 := by nlinarith only [sq_nonneg (t+1/2)]
  have minus : 0 ≤ 3*t^2-3*t+2 := by nlinarith only [sq_nonneg (t-1/2)]
  have c1 := mul_nonneg (sub_nonneg.mpr hi) plus
  have c2 := mul_nonneg (show 0≤1+t by linarith only [lo]) minus
  rw [abs_le]
  fin_cases l <;> norm_num [p,curve,derivative_sub,derivative_add,derivative_mul,derivative_pow] <;>
    first | constructor | skip
  all_goals nlinarith only [lo,hi,sq,sq4,c1,c2,sq_nonneg t,sq_nonneg (t^2-1/3)]

theorem floor_model (r : Fin 47) (j : Nat) (x : ℤ) (h : rowOK x (raw r) j=true) :
    let t := (x:ℝ)/D
    ((word r j 0:ℝ) ≤ 2^26*Dihedral.rad t ∧ 2^26*Dihedral.rad t < (word r j 0:ℝ)+1) ∧
    ∀ l : Fin 6, (word r j l.succ:ℝ) ≤ -2^27*Harmonic.leg (l.val+1) t ∧
      -2^27*Harmonic.leg (l.val+1) t < (word r j l.succ:ℝ)+1 := by
  let t := (x:ℝ)/(D:ℝ)
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨pos,z0⟩,lo⟩,hi⟩,all⟩ := h
  let z := word r j 0
  have dz : word r j 0=signed (raw r) (7*j) := by simp [word]
  have zx : (0:ℝ)≤z := by dsimp [z]; rw [dz]; exact_mod_cast z0
  have lp : (z:ℝ)^2*(2*((D:ℝ)-(x:ℝ))) ≤ 2^52*(D:ℝ) := by dsimp [z]; rw [dz]; exact_mod_cast lo
  have up : 2^52*(D:ℝ) < ((z:ℝ)+1)^2*(2*((D:ℝ)-(x:ℝ))) := by dsimp [z]; rw [dz]; exact_mod_cast hi
  have pos' : 0 < 2*((D:ℝ)-(x:ℝ)) := by exact_mod_cast pos
  have arg : 0<2-2*t := by dsimp [t,D] at *; norm_num at *; linarith only [pos']
  have sq := Real.sq_sqrt arg.le
  have hp := Real.sqrt_pos.mpr arg
  constructor
  · change (z:ℝ) ≤ 2^26*Dihedral.rad t ∧ 2^26*Dihedral.rad t < (z:ℝ)+1
    rw [Dihedral.rad,← div_eq_mul_inv]
    refine ⟨(le_div_iff₀ hp).mpr (le_of_sq_le_sq ?_ (by positivity)),(div_lt_iff₀ hp).mpr ?_⟩
    · rw [mul_pow,sq]; dsimp [t,D] at lp ⊢; norm_num at lp ⊢; linarith only [lp]
    · have hh : (2^26:ℝ)^2 < (((z:ℝ)+1)*Real.sqrt (2-2*t))^2 := by
        rw [mul_pow,sq]; dsimp [t,D] at up ⊢; norm_num at up ⊢; linarith only [up]
      exact (sq_lt_sq₀ (by norm_num) (mul_nonneg (by positivity) hp.le)).mp hh
  · intro l
    have h := (CAP.Enum.allBelow_iff _ _).mp all l.val l.isLt
    have rawH := Bool.and_eq_true_iff.mp h
    have ln : word r j l.succ *denom ≤ -(2^27)*ls x l := of_decide_eq_true rawH.1
    have hn : -(2^27)*ls x l < (word r j l.succ +1)*denom := of_decide_eq_true rawH.2
    have left : (word r j l.succ:ℝ)*(denom:ℝ) ≤ -2^27*(ls x l:ℝ) := by exact_mod_cast ln
    have right : -(2^27)*(ls x l:ℝ) < ((word r j l.succ:ℝ)+1)*(denom:ℝ) := by exact_mod_cast hn
    rw [ls_value,p_eval] at left right
    dsimp [denom,D] at left right ⊢; norm_num at left right ⊢; constructor <;> linarith only [left,right]
#print axioms curvature
#print axioms floor_model
end
end T20.Rank.Radial
