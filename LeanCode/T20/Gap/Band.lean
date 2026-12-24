import T20.Gap.Partition
namespace T20.Gap
open T20.Inner T20.Separation Finset
noncomputable section

def mix (r s : Witness) (l u t a b v : ℝ) :=
  (u-t)*marked r t a b v+(t-l)*marked s t a b v
def Band (r s : Witness) (l u θ : ℝ) :=
  ∀ t∈Set.Icc l u,∀ a∈Set.Icc (-1:ℝ) θ,∀ b∈Set.Icc (-1:ℝ) 0.778,
    ∀ v : ℝ, v^2 = Bern.det t a b → 0 ≤ mix r s l u t a b v

theorem flip (r s : Witness) (l u t a b v : ℝ) :
    mix r s l u t b a v=mix r s l u t a b v := by
  have e (w : Witness) : marked w t b a v=marked w t a b v := by
    unfold marked slack aperture
    ring
  rw [mix,mix,e,e]

def Common (Y : Config) (i j : I) (θ : ℝ) :=
  ∃ k∈others i j, θ≤gram Y i k ∧ θ≤gram Y j k

theorem common_of_band {r s : Witness} {l u θ : ℝ} (hr : r ∈ witnesses) (hs : s ∈ witnesses)
    (fr : Ordinary r) (fs : Ordinary s) (good : Band r s l u θ)
    (lh : -1<l) (uh : u<1) (ne : l<u) {Y : Config} (ha : admissible Y)
    (stat : stationary Y) (hu : energy Y ≤ ceiling) {i j : I} (ij : i < j)
    (ht : gram Y i j ∈ Set.Icc l u) : Common Y i j θ := by
  by_contra none
  have cap := cap0778 ha stat hu
  have pos : 0<1-gram Y i j^2 := by
    nlinarith only [mul_pos (show 0<1+gram Y i j by linarith only [lh,ht.1])
      (show 0<1-gram Y i j by linarith only [uh,ht.2])]
  let n := oriented (Y i) (Y j) 1
  let t := gram Y i j
  have nr := negative ha stat hu hr fr ij pos (by norm_num : (1:ℝ)^2=1)
  have ns := negative ha stat hu hs fs ij pos (by norm_num : (1:ℝ)^2=1)
  have h : 0≤ (u-t)*sumMarked Y i j n r+(t-l)*sumMarked Y i j n s := by
    simp only [sumMarked,mul_sum,←sum_add_distrib]
    refine sum_nonneg fun k hk => ?_
    have ik := (mem_erase.mp (mem_erase.mp hk).2).1.symm
    have jk := (mem_erase.mp hk).1.symm
    have a := lohi ha cap ik
    have b := lohi ha cap jk
    have det : signed Y i j n k ^ 2=Bern.det t (gram Y i k) (gram Y j k) :=
      projected_square (ha.2 i) (ha.2 j) (ha.2 k) (by norm_num : (1:ℝ)^2=1) pos
    change 0 ≤ mix r s l u t (gram Y i k) (gram Y j k) (signed Y i j n k)
    by_cases h₁ : gram Y i k≤θ
    · exact good t ht _ ⟨a.1,h₁⟩ _ b _ det
    · have h₂ : gram Y j k ≤ θ := le_of_not_ge fun p => none ⟨k,hk,le_of_not_ge h₁,p⟩
      rw [flip]
      exact good t ht _ ⟨b.1,h₂⟩ _ a _ (det.trans (by unfold Bern.det;ring))
  have low : l ≤ t := ht.1
  have high : t ≤ u := ht.2
  rcases lt_or_eq_of_le high with lt|eq
  · exact (not_lt_of_ge h) (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr lt) nr) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr low) ns.le))
  · exact (not_lt_of_ge h) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr high) nr.le)
      (mul_neg_of_pos_of_neg (sub_pos.mpr (ne.trans_eq eq.symm)) ns))
#print axioms common_of_band
end
end T20.Gap
