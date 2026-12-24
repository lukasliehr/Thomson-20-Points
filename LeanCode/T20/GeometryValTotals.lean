import T20.GeometryValShares

/-! Reduction of the energy comparison at one pole to four kinds of triples. -/
noncomputable section
namespace T20.Valence.Data
open Finset T20.Inner Rank T20.Separation
variable (D : Data) (Y : Config)

def domain : Prop :=
  ∀ i j, i < j → (D.spans (edge (D.classes i) (D.classes j))).contains (gram Y i j)

theorem ordinary {a b c : Cl} (ha : a ≠ 2) (hb : b ≠ 2) (hc : c ≠ 2) (u v w : ℝ) :
    D.slack a b c u v w = D.slack 1 1 1 u v w := by
  simp only [slack, constant, cas, share, basic, mixed, term, force, weight, directed, angular,
    amp, column, edge, if_neg ha, if_neg hb, if_neg hc, if_neg (by decide : (1:Cl) ≠ 2)]

theorem on_sorted (hv : D.Valid) (ha : admissible Y) (hd : D.domain Y)
    {i j k : I} (h : i < j) (g : j < k) :
    0 ≤ D.slack (D.classes i) (D.classes j) (D.classes k)
      (gram Y i j) (gram Y i k) (gram Y j k) := by
  rcases ordered_classes (d:=D.d) h g with ⟨hi, p⟩ | ⟨hi,e,f,t⟩
  · have hcheck : D.Checked (D.classes i) (D.classes j) (D.classes k) := by
      rcases p with ⟨b,c⟩ | ⟨b,c⟩ | ⟨b,c⟩ <;>
        simp only [classes, hi, kind_zero, b, c] <;> first | exact hv.both | exact hv.first | exact hv.neither
    exact hcheck Y ha i j k (hd i j h) (hd i k (h.trans g)) (hd j k g)
  · unfold classes
    rw [D.ordinary e f t]
    exact hv.ordinary Y ha i j k
      (by simpa [classes, edge, e, f] using! hd i j h)
      (by simpa [classes, edge, e, t] using! hd i k (h.trans g))
      (by simpa [classes, edge, f, t] using! hd j k g)

theorem mixed_bound (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778)
    {i j k : I} (h : i < j) (g : j < k) :
    rootMixed (D.corrected Y) i j k ≤
      D.mixed (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  have ht : ∀ i j k, i ≠ j → i ≠ k → D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) :=
    fun _ _ _ hi hj => D.term_le Y hv ha hc hi hj
  have hn := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (ht i j k h.ne (h.trans g).ne) (ht i k j (h.trans g).ne h.ne))
      (ht j i k h.ne' g.ne)) (ht j k i g.ne h.ne'))
    (ht k i j (h.trans g).ne' g.ne')) (ht k j i g.ne' (h.trans g).ne')
  simpa only [rootMixed, mixed, show gram Y j i = gram Y i j from real_inner_comm _ _,
    show gram Y k i = gram Y i k from real_inner_comm _ _,
    show gram Y k j = gram Y j k from real_inner_comm _ _] using hn

theorem claim (hv : D.Valid) (ha : admissible Y) (hd : D.domain Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778)
    (i j k : I) (h : i < j) (g : j < k) :
    D.bound i j k + rootMixed (D.corrected Y) i j k ≤
      shares (D.distributed Y) i j k + 0 := by
  have hs := D.on_sorted Y hv ha hd h g
  have hm := D.mixed_bound Y hv ha hc h g
  unfold slack at hs
  change D.constant _ _ _ + _ ≤
    D.share (D.classes i) (D.classes j) (D.classes k) (gram Y i j) +
    D.share (D.classes i) (D.classes k) (D.classes j) (gram Y i k) +
    D.share (D.classes j) (D.classes k) (D.classes i) (gram Y j k) + 0
  linarith only [hs,hm]

theorem energy_le (hv : D.Valid) (hb : balanced D.d = true) (ha : admissible Y)
    (hs : stationary Y) (hd : D.domain Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) :
    (D.income:ℝ)/2^48 ≤ energy Y := by
  have hp (i j : I) (h : i < j) : shareSum (D.distributed Y) i j +
      rootPair (D.corrected Y) i j + D.zpair Y i j ≤ ‖Y i - Y j‖⁻¹ + 0 + 0 := by
    have he : shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j :=
      if hi : i = 0 then by subst i; exact D.from_pole Y hb h.ne'
      else D.others Y h hi
    linarith only [he, D.radial_le Y hv ha hc h]
  have ht := account (Y:=Y) (D.distributed Y) (rootMixed (D.corrected Y)) D.bound
    (fun _ _ _ => 0) (rootPair (D.corrected Y)) (D.zpair Y) (fun _ _ => 0) (fun _ _ => 0)
    (rootConst (D.corrected Y)) 0
    (corrected_pos ha hs (D.roots Y) (D.weights Y))
    (D.zone_pos Y ha) hp (D.claim Y hv ha hd hc)
  simpa only [D.income_eq, D.zero Y, show pairs (fun _ _ => 0) = 0 by simp [pairs],
    show triples (fun _ _ _ => 0) = 0 by simp [triples], sub_zero, add_zero] using ht

end T20.Valence.Data

