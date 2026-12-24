import T20.Gap.Slices
import T20.SepCap

noncomputable section
namespace T20.Gap
open Real Rank T20.Inner T20.Separation Finset Bern CAP.ThreePoint

open scoped RealInnerProductSpace
variable {w : Witness} {Y : Config} {i j c : I} {n : V}

def aperture (t a b : ℝ) :=
  (b-t*a)*f a ^ 3 + (a-t*b)*f b ^ 3 + (1+t)*f t/18

theorem aperture_zero (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j) :
    ∑ k ∈ others i j, aperture (gram Y i j) (gram Y i k) (gram Y j k) = 0 := by
  have e (k : I) : aperture (gram Y i j) (gram Y i k) (gram Y j k) =
      Separation.residual Y i j k + (1+Separation.gram Y i j)*‖Y i-Y j‖⁻¹/18 := by
    simp only [aperture,f_eq ha,Separation.residual,Separation.forceProj,Separation.gram_symm Y j i]
  simp only [e,sum_add_distrib,sum_const,others_card hij,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [Separation.anchor_balance ha hs hij]


def marked (w : Witness) (t a b v : ℝ) :=
  slack w t a b + 1140*τ w/18 + (bonus w t a b v + bonus w t b a v) +
    ((w.opening:ℝ)/2^52)*aperture t a b

def sumMarked (Y : Config) (i j : I) (n : V) (w : Witness) : ℝ :=
  ∑ k ∈ others i j, marked w (gram Y i j) (gram Y i k) (gram Y j k) (signed Y i j n k)

def Ordinary (w : Witness) := ∀ (x y z : ℝ), x ∈ Set.Icc (-1:ℝ) 0.778 →
  y ∈ Set.Icc (-1:ℝ) 0.778 → z ∈ Set.Icc (-1:ℝ) 0.778 → 0 ≤ det x y z →
  0 ≤ slack w x y z

theorem lohi (ha : admissible Y) (hu : ∀ a b, a≠b → gram Y a b < 0.778)
    (hij : i ≠ j) : gram Y i j ∈ Set.Icc (-1:ℝ) 0.778 :=
  have hp := Separation.inner_sq_le (Y i) (Y j)
  by
    rw [ha.2,ha.2] at hp
    exact ⟨by unfold Separation.gram; nlinarith only [hp,sq_nonneg (⟪Y i,Y j⟫+1)],(hu i j hij).le⟩

def sel (i j : I) (s : I → ℝ) : Triple :=
  fun a b k => if a = i ∧ b = j then s k else 0

theorem sel_sum (hij : i < j) (s : I → ℝ) :
    triples (shares (sel i j s)) = ∑ k ∈ others i j, s k := by
  rw [← share_identity,pairs,sum_eq_single i]
  · rw [sum_eq_single j,if_pos hij,shareSum,← sum_filter]
    · refine sum_congr ?_ fun k _ => by simp [sel]
      ext k
      simp [others,and_comm,ne_comm]
    · intro b _ hb
      simp [sel,shareSum,hb]
    · simp
  · intro a _ ha
    simp [sel,shareSum,ha]
  · simp

theorem sym12 (w : Witness) (x y z : ℝ) : slack w y x z = slack w x y z := by
  unfold slack
  ring

theorem sym31 (w : Witness) (x y z : ℝ) : slack w z x y = slack w x y z := by
  unfold slack
  ring

theorem left_over (ha : admissible Y) (hu : ∀ a b, a≠b → gram Y a b < 0.778)
    (ho : Ordinary w) (hij : i < j) :
    (∑ k ∈ others i j, slack w (gram Y i j) (gram Y i k) (gram Y j k)) ≤
      triples (localSlack w Y) := by
  rw [← sel_sum hij]
  refine triples_mono fun a b k ab bk => ?_
  have ak := ab.trans bk
  simp only [shares,sel,localSlack]
  by_cases e : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := e
    simp [ab.ne',bk.ne']
  by_cases d : a = i ∧ k = j
  · obtain ⟨rfl,rfl⟩ := d
    simp [bk.ne,ab.ne',exchange Y b k]
    exact (sym12 _ _ _ _).le
  by_cases f : b = i ∧ k = j
  · obtain ⟨rfl,rfl⟩ := f
    simp [ab.ne,exchange Y a b,exchange Y a k]
    exact (sym31 _ _ _ _).le
  rw [if_neg e,if_neg d,if_neg f,zero_add,zero_add]
  exact ho _ _ _ (lohi ha hu ab.ne) (lohi ha hu ak.ne) (lohi ha hu bk.ne) (gram_det ha a b k)

theorem negative (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ ceiling)
    (hw : w ∈ witnesses) (ho : Ordinary w) (hij : i < j)
    (ht : 0 < 1 - gram Y i j ^ 2) {ε : ℝ} (hε : ε^2 = 1) :
    sumMarked Y i j (oriented (Y i) (Y j) ε) w < 0 := by
  have hb := both ha hw hij.ne ht hε
  have he := left_over ha (Separation.cap0778 ha hs hu) ho hij
  have hm := ledger ha hs w
  dsimp only at hb
  simp only [sumMarked,marked,sum_add_distrib,← mul_sum,aperture_zero ha hs hij.ne,
    mul_zero,add_zero,sum_const,others_card hij.ne,nsmul_eq_mul,Nat.cast_ofNat] at hb ⊢
  linarith only [hu,positive_budget hw,hb,he,hm]

#print axioms negative
end T20.Gap
