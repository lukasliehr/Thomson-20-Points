import T20.HullTangentFrame
import T20.GeometryValSelection
import Mathlib.Data.Finset.Sort
namespace T20.Five
open Finset Real CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def occupants (Y : Config) (n : V) := univ.filter fun i => (0.79:ℝ) ≤ ⟪n,Y i⟫

theorem chord_small {x y n : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (hn : ‖n‖=1)
    (here : 0.79≤⟪n,y⟫) (cap : ⟪x,y⟫≤0.778) : ⟪n,x⟫≤0.99999 := by
  have d := real_inner_le_norm (n-x) y
  rw [inner_sub_left,hy,mul_one] at d
  have e : (0.012:ℝ)≤‖n-x‖ := by linarith only [d,here,cap]
  nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤0.012) e,
    show ‖n-x‖^2=2-2*⟪n,x⟫ by rw [norm_sub_sq_real,hx,hn];ring]

theorem projected {n x : V} (F : TangentFrame n) (hx : ‖x‖=1)
    (lo : 0.79≤⟪n,x⟫) (hi : ⟪n,x⟫≤0.99999) :
    2.7*(1-⟪n,x⟫) ≤ ‖F.project x‖ ∧ F.project x≠0 := by
  have r := F.norm_sq x
  rw [hx,one_pow] at r
  have p : 0 < 2.7*(1-⟪n,x⟫) := by linarith only [hi]
  have h := mul_nonneg (show 0≤1-⟪n,x⟫ by linarith only [hi])
    (show 0≤1+⟪n,x⟫-2.7^2*(1-⟪n,x⟫) by linarith only [lo])
  have le := (sq_le_sq₀ p.le (norm_nonneg (F.project x))).mp (by nlinarith only [h,r])
  exact ⟨le,norm_pos_iff.mp (p.trans_le le)⟩

theorem angular {n x y : V} (F : TangentFrame n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (x0 : 0.79≤⟪n,x⟫) (x1 : ⟪n,x⟫≤0.99999)
    (y0 : 0.79≤⟪n,y⟫) (y1 : ⟪n,y⟫≤0.99999) (sep : ⟪x,y⟫≤0.778) :
    cos ((F.project x).arg-(F.project y).arg)<1/2 := by
  obtain ⟨a,p⟩ := projected F hx x0 x1
  obtain ⟨b,q⟩ := projected F hy y0 y1
  have d := F.dot x y
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] at d
  have eq : cos ((F.project x).arg-(F.project y).arg) =
      (⟪x,y⟫-⟪n,x⟫*⟪n,y⟫)/(‖F.project x‖*‖F.project y‖) := by
    rw [←d,Real.cos_sub,Complex.cos_arg p,Complex.cos_arg q,Complex.sin_arg,Complex.sin_arg]
    field_simp [norm_ne_zero_iff.mpr p,norm_ne_zero_iff.mpr q] <;> ring
  rw [eq,div_lt_iff₀ (mul_pos (norm_pos_iff.mpr p) (norm_pos_iff.mpr q))]
  have w := mul_le_mul a b (by linarith only [y1]) (norm_nonneg _)
  nlinarith only [w,sep,x0,y0,mul_nonneg (sub_nonneg.mpr x0) (sub_nonneg.mpr y0)]

private theorem gap_gt {t : ℝ} (p : 0≤t) (h : cos t<1/2) : π/3<t := by
  by_contra! le
  have r := cos_le_cos_of_nonneg_of_le_pi p (by linarith only [pi_pos] : π/3≤π) le
  rw [Real.cos_pi_div_three] at r
  linarith

theorem six_angles (s : Finset ℝ) (hc : s.card = 6) (bounds : ∀ x∈s, -π<x ∧ x≤π)
    (sep : ∀ x∈s, ∀ y∈s, x≠y → cos (x-y)<1/2) : False := by
  let p := s.orderEmbOfFin hc
  have mem (i) : p i∈s := s.orderEmbOfFin_mem hc i
  have step (i j : Fin 6) (h : i<j) : π/3 < p j-p i :=
    gap_gt (sub_nonneg.mpr (p.strictMono h).le) (sep _ (mem j) _ (mem i) (p.injective.ne h.ne'))
  have last : π/3 < 2*π-(p 5-p 0) := by
    apply gap_gt (by linarith only [(bounds _ (mem 5)).2,(bounds _ (mem 0)).1])
    rw [Real.cos_two_pi_sub]
    exact sep _ (mem 5) _ (mem 0) (p.injective.ne (by decide))
  linarith only [last,step 0 1 (by decide),step 1 2 (by decide),step 2 3 (by decide),
    step 3 4 (by decide),step 4 5 (by decide)]

theorem at_most_five {Y : Config} (ha : admissible Y) {n : V} (hn : ‖n‖=1)
    (top : ∀ i,⟪n,Y i⟫≤0.99999)
    (sep : ∀ i j,i≠j→⟪Y i,Y j⟫≤0.778) : (occupants Y n).card≤5 := by
  obtain ⟨F⟩ := tangent_frame n hn
  let angle := fun i => (F.project (Y i)).arg
  have angles (i) (hi : i∈occupants Y n) (j) (hj : j∈occupants Y n) (ne : i≠j) :
      cos (angle i-angle j)<1/2 :=
    angular F (ha.2 i) (ha.2 j) (mem_filter.mp hi).2 (top i) (mem_filter.mp hj).2 (top j) (sep i j ne)
  by_contra! bad
  obtain ⟨S,hS,sz⟩ := Finset.exists_subset_card_eq (show 6≤(occupants Y n).card from bad)
  have inj : Set.InjOn angle S := by
    intro i hi j hj e
    by_contra ne
    have z := angles i (hS hi) j (hS hj) ne
    rw [e,sub_self,cos_zero] at z;norm_num at z
  apply six_angles (S.image angle) ((card_image_of_injOn inj).trans sz)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  · intro x hx y hy ne
    obtain ⟨i,a,rfl⟩ := mem_image.mp hx
    obtain ⟨j,b,rfl⟩ := mem_image.mp hy
    exact angles i (hS a) j (hS b) (fun e => ne (congrArg angle e))
#print axioms at_most_five
end
end T20.Five
