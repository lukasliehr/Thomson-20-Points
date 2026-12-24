import T20.SepRootedSums
import T20.SepZonalTrace

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation
open T20.Rank.Zonal

def availableAt (i : Label) := (univ : Finset Label).erase i

def angular {d : ℕ} (Y : Config) (m : Fin d→ℕ) (W : Fin d→Label→Label→ℝ) (i j k : Label) :=
  ∑ a,W a i j*W a i k*tangentPower (gram Y i j) (gram Y i k) (gram Y j k) (m a)

def zonal {d : ℕ} (Y : Config) (m : Fin d→Fin 25) (W : Fin d→Label→ℝ) (i j : Label) :=
  ∑ a,W a i*W a j*legendreValue (gram Y i j) (m a)

def zdiag {d : ℕ} (Z : Fin d→Label→ℝ) (i : Label) := ∑ a,Z a i^2

theorem angular_nonneg {d : ℕ} {Y : Config} (ha : admissible Y)
    (m : Fin d→ℕ) (W : Fin d→Label→Label→ℝ) (i : Label) :
    0≤ ∑ j∈availableAt i,(angular Y m W i j j+∑ k∈others i j,angular Y m W i j k) := by
  have h (a : Fin d) := rooted_sum ha (Y i) (ha.2 i) (m a) (W a i) (availableAt i)
  have hp := sum_nonneg (s:=univ) (fun a _ => h a)
  apply hp.trans_eq
  simp only [angular,gram,real_inner_self_eq_norm_sq,ha.2,one_pow,tangent_diag,← sq,
    sum_add_distrib]
  congr 1
  · exact sum_comm
  · rw [sum_comm]
    apply sum_congr rfl
    exact fun j _ => sum_comm

theorem erased_coeff (f : Label→Label→ℝ) :
    (∑ i,∑ j∈availableAt i,f i j) = ∑ i,∑ j,if i=j then 0 else f i j := by
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_add (s:=univ) (fun j => if i=j then 0 else f i j) (mem_univ i)]
  simp only [ite_true,if_pos rfl,add_zero,availableAt]
  exact sum_congr rfl fun j hj => (if_neg (Ne.symm (mem_erase.mp hj).1)).symm

theorem charged_zonal_nonneg {d : ℕ} {Y : Config} (ha : admissible Y)
    (m : Fin d→Fin 25) (W : Fin d→Label→ℝ) :
    0≤∑ i,∑ j∈availableAt i,(zonal Y m W i j+(zdiag W i+zdiag W j)/38) := by
  rw [erased_coeff]
  apply signed_charge
  · intro i
    simp only [zonal,zdiag,gram,real_inner_self_eq_norm_sq,ha.2,one_pow,legendre_one,mul_one,sq]
  · have h := sum_nonneg (s:=univ) (fun a _ => legendre_positive (m a) univ Y ha.2 (W a))
    apply h.trans_eq
    unfold zonal
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm

def share {dz da : ℕ} (Y : Config) (o : Fin dz→Fin 25) (Z : Fin dz→Label→ℝ)
    (m : Fin da→ℕ) (W : Fin da→Label→Label→ℝ) (forceWeight : Label→Label→ℝ) (i j : Label) :=
  (‖Y i-Y j‖⁻¹-(zonal Y o Z i j+(zdiag Z i+zdiag Z j)/38)-angular Y m W i j j-
    forceWeight i j*(1+gram Y i j)*‖Y i-Y j‖⁻¹/2)/18

def triple {dz da : ℕ} (Y : Config) (o : Fin dz→Fin 25) (Z : Fin dz→Label→ℝ)
    (m : Fin da→ℕ) (W : Fin da→Label→Label→ℝ) (forceWeight : Label→Label→ℝ)
    (extra : Label→Label→Label→ℝ) (i j k : Label) :=
  share Y o Z m W forceWeight i j+extra i j k-angular Y m W i j k-forceWeight i j*forceProj Y i j k

theorem row_force {Y : Config} (ha : admissible Y) (hs : stationary Y) (v : ℝ) {i j : Label} (hne : i≠j) :
    (∑ k∈others i j,v*forceProj Y i j k) = -v*(1+gram Y i j)*‖Y i-Y j‖⁻¹/2 := by
  rw [←mul_sum,sum_anchors hne,proj_sum hs,proj_self]
  linear_combination -(v/2)*proj_anchor ha hne

/-- Subtract all factored zonal and rooted squares, and any real weighted
stationary projection. A balanced redistribution is permitted separately
for every pair. Each free pair has precisely 18 available third labels. -/
theorem triple_budget {dz da : ℕ} {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (o : Fin dz→Fin 25) (Z : Fin dz→Label→ℝ) (m : Fin da→ℕ) (W : Fin da→Label→Label→ℝ)
    (forceWeight : Label→Label→ℝ) (extra : Label→Label→Label→ℝ)
    (he : ∀ i j, i≠j → (∑ k∈others i j,extra i j k)=0) :
    (∑ i,∑ j∈availableAt i,∑ k∈others i j,triple Y o Z m W forceWeight extra i j k) ≤ 2*energy Y := by
  have row (i j : Label) (hne : i≠j) :
      (∑ k∈others i j,triple Y o Z m W forceWeight extra i j k) =
        ‖Y i-Y j‖⁻¹-(zonal Y o Z i j+(zdiag Z i+zdiag Z j)/38)-
        (angular Y m W i j j+∑ k∈others i j,angular Y m W i j k) := by
    simp only [triple,sum_sub_distrib,sum_add_distrib,sum_const,others_card hne,nsmul_eq_mul,
      he _ _ hne,row_force ha hs _ hne,share]
    ring
  have hre := sum_congr (s₁:=univ) rfl fun i _ => sum_congr (s₁:=availableAt i) rfl fun j hj =>
    row i j (Ne.symm (mem_erase.mp hj).1)
  rw [hre]
  simp only [sum_sub_distrib]
  have e := twice_energy Y
  have energy_sum : (∑ i,∑ j∈availableAt i,‖Y i-Y j‖⁻¹) = 2*energy Y := by
    rw [erased_coeff, e]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs with h <;> simp_all
  linarith only [energy_sum,charged_zonal_nonneg ha o Z,sum_nonneg (s:=univ) (fun i _ => angular_nonneg ha m W i)]

#print axioms triple_budget
end T20.Separation
