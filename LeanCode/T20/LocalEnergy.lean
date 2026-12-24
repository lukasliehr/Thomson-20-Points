import T20.Stationary
import T20.LocalRemainder
import T20.LocalFormSum
import T20.LocalRotation
import Mathlib.Tactic.FieldSimp
namespace T20.Local
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace
def mass (d : Config) := ∑ i, ‖d i‖^2
def upperSum (f : Fin 20 → Fin 20 → ℝ) := ∑ i, ∑ j, if i < j then f i j else 0
theorem inner_radial {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    inner ℝ x (y-x) = -‖y-x‖^2/2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,hx,hy,real_inner_comm y x]
  ring
private def forceScalar (X d : Config) (i j : Fin 20) : ℝ :=
  (‖X i-X j‖⁻¹)^3 * (inner ℝ (X j) (d i) - inner ℝ (X i) (X j)*inner ℝ (X i) (d i))
private theorem force_total (X d : Config) (hs : stationary X) :
    upperSum (fun i j => forceScalar X d i j+forceScalar X d j i)=0 := by
  have h (i : Fin 20) : ∑ j,forceScalar X d i j = 0 := by
    have e := congrArg (fun x : V => inner ℝ x (d i)) (hs i)
    simpa only [forceScalar,sum_inner,real_inner_smul_left,inner_sub_left,inner_zero_left] using e
  have all : (∑ i, ∑ j, forceScalar X d i j)=0 := by simp only [h,sum_const_zero]
  have diag (i : Fin 20) : forceScalar X d i i=0 := by simp [forceScalar]
  have e := sum_diag_cross univ (forceScalar X d)
  simpa only [diag,sum_const_zero,zero_add,all,upperSum] using e.symm

private theorem pair_bound (X Y : Config) (hx : admissible X) (hy : admissible Y) {i j : Fin 20} (hij : i < j)
    (hu : 0.61 ≤ ‖X i-X j‖^2) (hd : |inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j)| ≤ 0.00566) :
    let d := Y-X
    LocalForm.pairTerm (X i) (X j) (d i) (d j) + (forceScalar X d i j+forceScalar X d j i) -
        726*3.5*(inner ℝ (d i) (d j))^2 ≤ ‖Y i-Y j‖⁻¹-‖X i-X j‖⁻¹ := by
  let d := Y-X; let L := inner ℝ (X j) (d i)+inner ℝ (X i) (d j); let q := inner ℝ (d i) (d j)
  let u := ‖X i-X j‖; let v := ‖Y i-Y j‖
  have u0 : 0 < u := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne))
  have v0 : 0 < v := norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij.ne))
  have ed : inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j)=L+q := by
    have ei : Y i=X i+d i := by dsimp [d]; abel
    have ej : Y j=X j+d j := by dsimp [d]; abel
    rw [ei,ej]
    simp only [inner_add_left,inner_add_right,L,q,real_inner_comm (d i) (X j)]
    ring
  have eh : L+q = u^2*(1-(v/u)^2)/2 := by
    have ex : u^2=2-2*inner ℝ (X i) (X j) := by dsimp [u]; rw [norm_sub_sq_real,hx.2,hx.2]; ring
    have ey : v^2=2-2*inner ℝ (Y i) (Y j) := by dsimp [v]; rw [norm_sub_sq_real,hy.2,hy.2]; ring
    field_simp [u0.ne']; nlinarith only [ed,ex,ey]
  have hR := Remainder.inverse_chord u (v/u) L q u0 (div_pos v0 u0) hu (ed ▸ hd) eh
  rw [show u*(v/u)=v by field_simp] at hR
  have ul : (0.78:ℝ) ≤ u := le_of_sq_le_sq (by nlinarith only [hu]) u0.le
  have low : (0.78:ℝ)^5 ≤ u^5 := pow_le_pow_left₀ (by norm_num) ul 5
  have invBound : (u⁻¹)^5 ≤ 3.5 := by
    rw [inv_pow,← one_div]
    apply (div_le_iff₀ (pow_pos u0 5)).mpr
    linarith only [low]
  have rad (k) : inner ℝ (X k) (d k) = -‖d k‖^2/2 := inner_radial (hx.2 k) (hy.2 k)
  have fi : forceScalar X (Y-X) i j = (u⁻¹)^3 *
      (inner ℝ (X j) (d i) - inner ℝ (X i) (X j)*(-‖d i‖^2/2)) := by
    change (u⁻¹)^3 * (inner ℝ (X j) (d i) - inner ℝ (X i) (X j)*inner ℝ (X i) (d i)) = _
    rw [rad i]
  have fj : forceScalar X (Y-X) j i = (u⁻¹)^3 *
      (inner ℝ (X i) (d j) - inner ℝ (X i) (X j)*(-‖d j‖^2/2)) := by
    change (‖X j-X i‖⁻¹)^3 * (inner ℝ (X i) (d j) - inner ℝ (X j) (X i)*inner ℝ (X j) (d j)) = _
    rw [rad j, real_inner_comm (X i) (X j), norm_sub_rev (X j) (X i)]
  change LocalForm.pairTerm (X i) (X j) (d i) (d j) + _ - 726*3.5*q^2 ≤ v⁻¹-u⁻¹
  rw [fi,fj]
  change (u⁻¹)^3*(q-inner ℝ (X i) (X j)*(‖d i‖^2+‖d j‖^2)/2)+1.474*(u⁻¹)^5*L^2+
    ((u⁻¹)^3*(inner ℝ (X j) (d i) - inner ℝ (X i) (X j)*(-‖d i‖^2/2))+
     (u⁻¹)^3*(inner ℝ (X i) (d j) - inner ℝ (X i) (X j)*(-‖d j‖^2/2))) - _ ≤ _
  simp only [div_eq_mul_inv,one_mul,← inv_pow] at hR
  dsimp only [L] at hR ⊢
  nlinarith only [hR, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr invBound)]

theorem pair_error_sum (d : Config) : 2*upperSum (fun i j => (inner ℝ (d i) (d j))^2) ≤ (mass d)^2 := by
  have e := sum_diag_cross univ (fun i j => (inner ℝ (d i) (d j))^2)
  have hn : 0 ≤ ∑ i, (inner ℝ (d i) (d i))^2 := sum_nonneg fun _ _ => sq_nonneg _
  have key : (∑ i, ∑ j, if i < j then (inner ℝ (d i) (d j))^2+(inner ℝ (d j) (d i))^2 else 0) =
      2*upperSum (fun i j => (inner ℝ (d i) (d j))^2) := by
    simp only [upperSum,mul_sum,mul_ite,mul_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h,real_inner_comm (d j) (d i),two_mul]
  rw [key] at e
  change _ ≤ (∑ i, ‖d i‖^2)^2
  linarith only [hn,e,inner_sum_bound d]

theorem energy_difference (X Y : Config) (hx : admissible X) (hs : stationary X) (hy : admissible Y)
    (hu : ∀ i j, i < j → 0.61 ≤ ‖X i-X j‖^2)
    (hd : ∀ i j, i < j → |inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j)| ≤ 0.00566) :
    LocalForm.pairSum X (Y-X)-726*1.75*(mass (Y-X))^2 ≤ energy Y-energy X := by
  let d := Y-X
  have h (i j : Fin 20) : (if i < j then LocalForm.pairTerm (X i) (X j) (d i) (d j) else 0) +
      (if i < j then forceScalar X d i j+forceScalar X d j i else 0) -
      726*3.5*(if i < j then (inner ℝ (d i) (d j))^2 else 0) ≤
      (if i < j then ‖Y i-Y j‖⁻¹ else 0) - (if i < j then ‖X i-X j‖⁻¹ else 0) := by
    by_cases h : i < j
    · simp only [if_pos h]; exact pair_bound X Y hx hy h (hu i j h) (hd i j h)
    · simp [h]
  have e := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at e
  have hf := force_total X d hs
  have he := pair_error_sum d
  change LocalForm.pairSum X d + upperSum (fun i j => forceScalar X d i j+forceScalar X d j i) -
    726*3.5*upperSum (fun i j => (inner ℝ (d i) (d j))^2) ≤ energy Y - energy X at e
  change LocalForm.pairSum X d-726*1.75*(mass d)^2 ≤ _
  linarith only [e,hf,he]
#print axioms energy_difference
end
end T20.Local
