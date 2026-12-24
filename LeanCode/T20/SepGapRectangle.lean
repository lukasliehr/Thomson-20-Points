import T20.SepCommon
import T20.SepWeighted
open Real
noncomputable section
namespace T20.Separation

def GapRect (a b : AnchorWitness) (lo hi θ cap : ℝ) : Prop :=
  ∀ t ∈ Set.Icc lo hi, ∀ r ∈ Set.Icc (-1) cap, ∀ s ∈ Set.Icc (-1) cap, r≤θ →
    (r+s)^2 ≤ 2+2*t → (r-s)^2 ≤ 2-2*t → 0 < (hi-t)*a.point t r s + (t-lo)*b.point t r s

theorem gap_rectangle (a b : AnchorWitness) (lo hi θ cap f₀ dx dy : ℝ)
    (hlo : -1<lo) (hhi : hi<1) (hθ : θ<1) (hcap : cap<1) (ha : -(1/2)≤a.c) (hb : -(1/2)≤b.c)
    (hf : (2-2*lo)*f₀^2≤1) (h₁ : dx^2≤2-2*θ) (h₂ : dy^2≤2-2*cap)
    (he : ∀ u ∈ Set.Icc dx 2, ∀ v ∈ Set.Icc dy 2, ∀ t ∈ Set.Icc lo hi,
      checkSide u v t ≤ 0 →
      0 < (hi-t)*(price a lo f₀ u v t+1/10^10)+(t-lo)*(price b lo f₀ u v t+1/10^10)) :
    GapRect a b lo hi θ cap := by
  intro t ht r hr s hs hsmall hp hm
  obtain ⟨xr,er⟩ := chord_mem (r:=r) ⟨hr.1,hsmall⟩ hθ h₁
  obtain ⟨ys,es⟩ := chord_mem hs hcap h₂
  have hh := he _ xr _ ys t ht (by rw [checkSide,er,es]; exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)))
  have row (w : AnchorWitness) (hw : -(1/2)≤w.c) :=
    price_unshifted_le w lo f₀ r s t ht.1 (ht.2.trans_lt hhi) (hr.2.trans_lt hcap) (hs.2.trans_lt hcap) hf
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0≤1+t by linarith [ht.1]),ht.2,hhi])
  have h := hh.trans_le (add_le_add (mul_le_mul_of_nonneg_left (row a ha) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (row b hb) (sub_nonneg.mpr ht.1)))
  exact pos_of_mul_pos_right (a:=(√(2-2*r))^3 * (√(2-2*s))^3) (by convert h using 1 <;> ring) (by positivity)

theorem point_swap (w : AnchorWitness) (t r s : ℝ) (hl : w.lin t r s = w.lin t s r) :
    w.point t r s = w.point t s r := by
  unfold AnchorWitness.point
  rw [hl]
  ring
end T20.Separation
