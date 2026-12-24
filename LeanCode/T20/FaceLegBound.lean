import T20.HarmonicPrice
namespace T20.Harmonic
open Finset
theorem leg_abs {Y : Config} (hy : admissible Y) (i j : Fin 20) (k : Nat) (hk : k ≤ 8) :
    |leg k (dot3 (Y i) (Y j))| ≤ 1 := by
  let K (a b : Fin 20) := leg k (dot3 (Y a) (Y b))
  have sym : K j i = K i j := by simp only [K,dot3_inner,real_inner_comm (Y j) (Y i)]
  have diag (a : Fin 20) : K a a = 1 := by simp only [K,dot3_inner,real_inner_self_eq_norm_sq,hy.2,one_pow,leg_one k hk]
  have ps (v : ℝ) := weighted_nonneg Y hy.2 k hk (fun a => (if a=i then 1 else 0)+(if a=j then v else 0))
  have expand (v : ℝ) : 0 ≤ 1+v*K i j+v*K j i+v*v := by
    have h := ps v
    change 0 ≤ ∑ a, ∑ b, (((if a=i then 1 else 0)+(if a=j then v else 0))*((if b=i then 1 else 0)+(if b=j then v else 0)))*K a b at h
    simp only [add_mul,mul_add,mul_assoc,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,sum_add_distrib] at h
    simpa [sum_add_distrib,diag,add_assoc,add_left_comm,add_comm] using h
  rw [abs_le]; change -1 ≤ K i j ∧ K i j ≤ 1
  constructor <;> linarith [expand 1,expand (-1),sym]
end T20.Harmonic
