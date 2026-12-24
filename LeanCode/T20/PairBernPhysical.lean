import T20.PairBernSound
import T20.HarmonicPrice
import Mathlib.Tactic
namespace T20.Pair.Bern
open Finset Polynomial CAP.Bernstein
noncomputable def value (r : ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (k,z)::xs => (z:ℝ)*r^k + value r xs
noncomputable def part (neg : Bool) (r : ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (k,z)::xs => (mag neg z : ℝ)*r^k + part neg r xs

private theorem parts_sub (r : ℝ) (xs : List (Nat × Int)) : part false r xs - part true r xs = value r xs := by
  induction xs with
  | nil => simp [part,value]
  | cons p xs ih =>
    rcases p with ⟨k,z⟩
    have hi : (z.toNat:ℤ) - ((-z).toNat:ℤ) = z := by omega
    have hr : (mag false z:ℝ) - (mag true z:ℝ) = z := by dsimp [mag]; exact_mod_cast hi
    simp only [part,value]
    linear_combination ih + (r^k)*hr

private theorem scalePoly (c : ℕ) (F : ℕ[X]) (u v : ℝ) : homE 13 (C c * F) u v = (c:ℝ)*homE 13 F u v := by
  unfold homE
  rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [coeff_C_mul]; push_cast; ring
private theorem asPoly_real (A B D : Nat) (neg : Bool) (r u v : ℝ)
    (huv : u+v=1) (hr : (A:ℝ)*u+(B:ℝ)*v=(D:ℝ)*r) (xs : List (Nat × Int))
    (hx : xs.all (fun p => decide (p.1 ≤ 13)) = true) :
    homE 13 (asPoly A B D neg xs) u v = (D:ℝ)^13 * part neg r xs := by
  induction xs with
  | nil => simp [asPoly,part,homE]
  | cons p xs ih =>
    rcases p with ⟨k,z⟩
    have hc := Bool.and_eq_true_iff.mp hx
    have hk : k≤13 := of_decide_eq_true hc.1
    have hd : (D:ℝ)*u+(D:ℝ)*v=D := by rw [← mul_add,huv,mul_one]
    have kp : (D:ℝ)^k * D^(13-k) = D^13 := by rw [← pow_add, show k+(13-k)=13 by omega]
    have hterm : ((D:ℝ)*r)^k*D^(13-k) = (D:ℝ)^13*r^k := by rw [mul_pow,← kp]; ring
    rw [asPoly,homE_add,scalePoly,(col2_spec A B D D 13 k hk u v).2,hr,hd,hterm,ih hc.2,part]; ring

noncomputable def numerator (l : Nat) (r : ℝ) : ℝ := if l=0 then 1 else -2*r*T20.Harmonic.leg l (1-r^2/2)
theorem value_eq (l : Fin 7) (r : ℝ) : value r (terms l) = 4096*numerator l r := by
  fin_cases l <;> norm_num [value,terms,numerator,T20.Harmonic.leg,CAP.Wsos.qV,CAP.Wsos.qPair,Nat.factorial] <;> ring
private theorem all_degrees (l : Fin 8) : (terms l).all (fun p => decide (p.1≤13)) = true := by fin_cases l <;> decide +kernel
theorem sum_num (A B D : Nat) (l : Fin 8) (r u v : ℝ) (huv : u+v=1) (hr : (A:ℝ)*u+(B:ℝ)*v=(D:ℝ)*r) :
    ∑ j ∈ range 14, (num A B D l j:ℝ)*hw 13 u v j = (D:ℝ)^13 * value r (terms l) := by
  calc
    _ = homE 13 (asPoly A B D false (terms l)) u v - homE 13 (asPoly A B D true (terms l)) u v := by
      unfold homE
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp [num,hw]; ring
    _ = _ := by rw [asPoly_real A B D false r u v huv hr _ (all_degrees l),asPoly_real A B D true r u v huv hr _ (all_degrees l),← mul_sub,parts_sub]
theorem sum_den (A B D : Nat) (r u v : ℝ) (huv : u+v=1) (hr : (A:ℝ)*u+(B:ℝ)*v=(D:ℝ)*r) :
    ∑ j ∈ range 14, (den A B D j:ℝ)*hw 13 u v j = (D:ℝ)^13*(4096*r) := by
  simpa [den,num,terms,asPoly,mag,value] using sum_num A B D (7 : Fin 8) r u v huv hr
end T20.Pair.Bern
