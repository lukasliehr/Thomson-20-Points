import T20.GeometryC11Approx0
import T20.GeometryC11Approx1
import T20.GeometryC11Approx2

noncomputable section
namespace T20.GeometryC11Majorant
def invRad (t : ℝ) := (Real.sqrt (1-t^2))⁻¹

theorem approx_inv {t : ℝ} (ht : t∈Set.Icc (0.2736:ℝ) 0.778) :
    0≤ invRad t ∧ invRad t≤2 ∧ |invRad t-L t|≤eps := by
  have ht0 : 0≤t := by linarith [ht.1]
  have ht2 : t^2≤0.778^2 := by nlinarith only [mul_self_le_mul_self ht0 ht.2]
  have hd : 0<1-t^2 := by linarith only [ht2]
  have hp : 0≤ invRad t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs : (1-t^2)*invRad t^2=1 := by rw [invRad,inv_pow,Real.sq_sqrt hd.le,mul_inv_cancel₀ hd.ne']
  have hlo := P1.checked t ht
  have hup := P2.checked t ht
  have hl : (L t-eps)^2 ≤ invRad t^2 := le_of_mul_le_mul_left (a:=1-t^2) (by linarith only [hs,hlo]) hd
  have hu : invRad t^2 ≤ (L t+eps)^2 := le_of_mul_le_mul_left (a:=1-t^2) (by linarith only [hs,hup]) hd
  have bound : invRad t^2 ≤ (2:ℝ)^2 :=
    le_of_mul_le_mul_left (a:=1-t^2) (by linarith only [hs,ht2]) hd
  exact ⟨hp,le_of_sq_le_sq bound (by norm_num),abs_le.mpr
    ⟨by linarith only [le_of_sq_le_sq hl hp], by linarith only [le_of_sq_le_sq hu (P0.checked t ht)]⟩⟩

def angleUpper (u v w : ℝ) := (w-u*v)*L u*L v+2*(4+eps)*eps

theorem cosine_upper {u v w : ℝ} (hu : u∈Set.Icc (0.2736:ℝ) 0.778)
    (hv : v∈Set.Icc (0.2736:ℝ) 0.778) (hw : w∈Set.Icc (-1:ℝ) 0.778) :
    (w-u*v)/(Real.sqrt (1-u^2)*Real.sqrt (1-v^2)) ≤ angleUpper u v w := by
  obtain ⟨u0,u2,ue⟩ := approx_inv hu
  obtain ⟨v0,v2,ve⟩ := approx_inv hv
  have he : 0≤eps := by norm_num [eps]
  have hL : |L v|≤2+eps := by
    rw [abs_le] at ve ⊢
    constructor <;> linarith only [ve.1,ve.2,v0,v2,he]
  have hwv : |w-u*v|≤2 := by
    rw [abs_le]
    have pu : 0≤u := by linarith [hu.1]
    have pv : 0≤v := by linarith [hv.1]
    constructor <;> nlinarith only [hw.1,hw.2,mul_nonneg pu pv,mul_le_mul hu.2 hv.2 pv (by norm_num : (0:ℝ) ≤ 0.778)]
  have hh : |invRad u*invRad v-L u*L v|≤(4+eps)*eps := by
    rw [show invRad u*invRad v-L u*L v = invRad u*(invRad v-L v)+(invRad u-L u)*L v by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg u0]
    linarith only [mul_le_mul u2 ve (abs_nonneg _) (by norm_num : (0:ℝ)≤2),
      mul_le_mul ue hL (abs_nonneg _) he]
  have h := mul_le_mul hwv hh (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  rw [← abs_mul] at h
  have h' := (le_abs_self _).trans h
  unfold angleUpper
  simp only [div_eq_mul_inv,mul_inv]
  change (w-u*v)*(invRad u*invRad v) ≤ _
  linarith only [h']

#print axioms cosine_upper
end T20.GeometryC11Majorant
