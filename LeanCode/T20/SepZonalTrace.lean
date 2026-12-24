import T20.SepLegendreFamily

open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Rank.Zonal

theorem legendre_abs (n : Fin 25) {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    |legendreValue ⟪x,y⟫ n| ≤ 1 := by
  let Y : Bool→V := fun b => if b then x else y
  have hn (b) : ‖Y b‖=1 := by cases b <;> simp [Y,hx,hy]
  have h₁ := legendre_positive n univ Y hn (fun _ => 1)
  have h₂ := legendre_positive n univ Y hn (fun b => if b then 1 else -1)
  simp only [Fintype.sum_bool,Y,if_true,if_false,Bool.false_eq_true,real_inner_self_eq_norm_sq,
    hx,hy,one_pow,legendre_one,real_inner_comm y x] at h₁ h₂
  rw [real_inner_comm y x]
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem gram_trace {ι κ : Type*} (n : Fin 25) (s : Finset ι) (r : Finset κ)
    (Y : ι→V) (hy : ∀ i,‖Y i‖=1) (A : κ→ι→ℝ) :
    0 ≤ ∑ i∈s,∑ j∈s,(∑ k∈r,A k i*A k j)*legendreValue ⟪Y i,Y j⟫ n := by
  have h := sum_nonneg (s:=r) (fun k _ => legendre_positive n s Y hy (A k))
  apply h.trans_eq
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

private theorem charge_mass (f : Fin 20 → ℝ) :
    (∑ i,∑ j,if i=j then 0 else f i) = 19*∑ i,f i := by
  have row (i : Fin 20) : (∑ j,if i=j then 0 else f i)=19*f i := by
    rw [← sum_erase_add (s:=univ) _ (mem_univ i)]
    simp only [ite_true,if_pos rfl,add_zero]
    calc
      _ = ∑ _j ∈ univ.erase i, f i := sum_congr rfl fun j hj => if_neg (Ne.symm (mem_erase.mp hj).1)
      _ = _ := by simp [card_erase_of_mem]
  simp only [row,mul_sum]

theorem signed_charge (A : Fin 20→Fin 20→ℝ) (d : Fin 20→ℝ) (hd : ∀ i,A i i=d i)
    (hA : 0≤∑ i,∑ j,A i j) :
    0≤∑ i,∑ j,if i=j then 0 else A i j+(d i+d j)/38 := by
  have split (i j : Fin 20) :
      (if i=j then 0 else A i j+(d i+d j)/38) =
        A i j-(if i=j then d i else 0)+
        ((if i=j then 0 else d i)+(if j=i then 0 else d j))/38 := by
    by_cases e : i=j
    · simp [e,hd]
    · simp [e,Ne.symm e]
  simp only [split,sum_add_distrib,sum_sub_distrib,← sum_div]
  have flip : (∑ i,∑ j,if j=i then 0 else d j) = 19*∑ i,d i :=
    sum_comm.trans (charge_mass d)
  simp only [sum_ite_eq,sum_ite_eq',mem_univ,if_true,charge_mass,flip]
  linarith only [hA]

end T20.Rank.Zonal
