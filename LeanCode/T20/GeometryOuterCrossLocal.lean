import T20.GeometryOuterCrossEstimates
import T20.GeometryOuterCrossModel
import T20.SepBands
import T20.SepRootedSums

open Finset T20.Inner
noncomputable section
namespace T20.Crossing
open T20.Separation T20.GeometryDiagonal
open Edge Kind Site

def boxes (Y : Config) := ∀ i j, i ≠ j → inBox (edge i j) (gram Y i j)

theorem box_D {u : ℝ} (hu : u ∈ Set.Icc (0.425:ℝ) 0.700) : inBox D u := by
  norm_num [inBox,span,Bern.Span.contains,lo,hi]
  constructor <;> linarith [hu.1,hu.2]
theorem box_S {u : ℝ} (hu : u ∈ Set.Icc (0.435:ℝ) 0.778) : inBox S u := by
  norm_num [inBox,span,Bern.Span.contains,lo,hi]
  constructor <;> linarith [hu.1,hu.2]

theorem sorted_box {Y : Config} (ha : admissible Y) (hc : Separated Y)
    (hm : Marked Y 0 1 2 3) {i j : Label} (h : i < j) :
    inBox (edge i j) (gram Y i j) := by
  by_cases hj : j.val < 4
  · have he : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨
        (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) :=
      (by decide +kernel : ∀ i j : Label, i < j → j.val < 4 →
        (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨
        (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3)) i j h hj
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact box_D (Constraints.diagonal₁ hm)
    · exact box_S (Constraints.side₁ hm)
    · exact box_S (Constraints.side₂ hm)
    · exact box_S (Constraints.side₃ hm)
    · exact box_S (Constraints.side₄ hm)
    · exact box_D (Constraints.diagonal₂ hm)
  · have hl := Separation.gram_neg_one ha i j
    by_cases hi' : i.val < 4 <;> norm_num [edge,hj,hi',inBox,span,Bern.Span.contains,lo,hi] <;> constructor <;> linarith only [hl,hc i j h.ne]

theorem boxes_of_mark {Y : Config} (ha : admissible Y) (hc : Separated Y)
    (hm : Marked Y 0 1 2 3) : boxes Y :=
  fun i j hij => (lt_or_gt_of_ne hij).elim (sorted_box ha hc hm)
    (fun h => by rw [edge_symm, Separation.gram_symm]; exact sorted_box ha hc hm h)

theorem dot_bound {Y : Config} (ha : admissible Y) (i j k : Label) :
    |gram Y j k - gram Y i j * gram Y i k| ≤ 1 := by
  have h := T20.Bern.gram_det ha i j k
  have hu : gram Y i j ^ 2 ≤ 1 := by
    simpa [gram,ha.2] using inner_sq_le (Y i) (Y j)
  unfold Bern.det at h
  exact le_of_sq_le_sq (by
    rw [sq_abs]
    linarith only [h,sq_nonneg (gram Y i j),mul_nonneg (sub_nonneg.mpr hu)
      (sq_nonneg (gram Y i k))]) zero_le_one

theorem scalar_product {a b c d m e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ m)
    (he : |c-d| ≤ e) : a*b*c - m*e ≤ b*(a*d) := by
  have h : |a*b*(c-d)| ≤ 1*m*e := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg b) zero_le_one) he (abs_nonneg _)
      (mul_nonneg zero_le_one ((abs_nonneg _).trans hb))
  linarith only [(le_abs_self _).trans h]

theorem loss_bound {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) :
    loss (vertex i) (edge i j) (edge i k) (gram Y i j) (gram Y i k) (gram Y j k) ≤
      force Y i j k := by
  rw [force, if_neg hij, Separation.forceProj]
  exact scalar_product (dot_bound ha i j k)
    (abs_mult (hb i j hij) _) (abs_estimate ha hik (hb i k hik))

theorem root_symm {Y : Config} (ha : admissible Y) (i j k : Label) :
    (roots Y).S Y i j k = (roots Y).S Y i k j := by
  unfold Roots.S
  refine sum_congr rfl (fun m _ => sum_congr rfl fun r _ => ?_)
  rw [Separation.gram_symm Y j k, mul_comm ((roots Y).amp i m r j)]
  exact congrArg (fun z => _ * z) (tangent_symm _ _ _ _)

theorem per_bound {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) :
    perRoot (vertex i) (edge i j) (edge i k) (gram Y i j) (gram Y i k) (gram Y j k) ≤
      force Y i j k + force Y i k j - (roots Y).S Y i j k - (roots Y).S Y i k j := by
  have h := loss_bound ha hb hik hij
  rw [Separation.gram_symm Y k j] at h
  rw [perRoot,← root_at Y hij hik,root_symm ha i k j]
  linarith only [h,loss_bound ha hb hij hik]

theorem valid_pair {Y : Config} (hy : admissible Y) (hb : boxes Y)
    {i j : Label} (h : i < j) :
    shareSum (terms Y) i j + rootPair ((roots Y).S Y) i j + zpair Y i j ≤
      ‖Y i - Y j‖⁻¹ + pairExtra Y i j + (0:ℝ) := by
  have he := share_count (fun t => share (edge i j) t (gram Y i j)) h
  change shareSum (terms Y) i j = _ at he
  rw [he,share_sum,allocated,ends_order h,root_pair hy h,pairExtra,zpair,corrections]
  linarith only [gain_estimate hy h.ne (hb i j h.ne),force_pair hy h]

def piece (Y : Config) (e : Kind) (i j : Label) := share (edge i j) e (gram Y i j)

theorem oriented {Y : Config} (ha : admissible Y) (hb : boxes Y)
    (hc : ∀ e, SlackOK e) {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ho : Ordered i j k) :
    scores (triangle i j k) + rootMixed ((roots Y).S Y) i j k ≤
    piece Y (triangle i j k) i j + piece Y (triangle i j k) i k +
      piece Y (triangle i j k) j k + rootMixed (force Y) i j k := by
  have hh := hc (triangle i j k) Y ha i j k
  simp only [slack,ho.1,ho.2] at hh
  have hx := per_bound ha hb hik.symm hjk.symm
  have hy := per_bound ha hb hjk hij.symm
  simp only [edge_symm k i,edge_symm k j,edge_symm j i,Separation.gram_symm Y k i,
    Separation.gram_symm Y k j,Separation.gram_symm Y j i] at hx hy
  unfold piece rootMixed
  linarith only [hx, hy, per_bound ha hb hij hik, hh (hb i j hij) (hb i k hik) (hb j k hjk)]

theorem valid_triple {Y : Config} (ha : admissible Y) (hb : boxes Y)
    (hc : ∀ e, SlackOK e) {i j k : Label} (hij : i < j) (hjk : j < k) :
    lower i j k + rootMixed ((roots Y).S Y) i j k ≤
      shares (terms Y) i j k + rootMixed (force Y) i j k := by
  have hik := hij.trans hjk
  rcases ordered_cases hij hjk with ho|ho
  · have hs := oriented ha hb hc hij.ne hik.ne hjk.ne ho
    simpa only [piece,lower,shares,terms,triangle_rotate i k j,triangle_swap j i k,
      triangle_rotate j k i] using hs
  · have hs := oriented ha hb hc hik.ne' hjk.ne' hij.ne ho
    simp only [piece,lower,shares,terms,triangle_rotate i k j,triangle_swap j i k,
      triangle_rotate j k i, ← triangle_rotate i j k, edge_symm k i,edge_symm k j,
      Separation.gram_symm Y k i,Separation.gram_symm Y k j,rootMixed] at hs ⊢
    linarith only [hs]

theorem numeric_score : 150.881568334 < weighted5 sizes scores - trace := by
  rw [trace,zonal_one,zonal_one]
  norm_num [weighted5,sizes,scores,scaleC,lossNum,lossDen,scaled,scale,zcoeff,zentry,zone,
    Fin.sum_univ_succ,List.getD]

theorem excluded (hc : ∀ e, SlackOK e) : ExcludeMarked := by
  refine all_of_fixed (fun Y ha hs hcap hm => ?_)
  have hb := boxes_of_mark ha hcap hm
  have hR : 0 ≤ 0 + pairs (rootPair ((roots Y).S Y)) + triples (rootMixed ((roots Y).S Y)) := by
    simpa only [rootConst,root_left,sum_const_zero] using (roots Y).pos ha
  have step := account (Y := Y) (terms Y) (rootMixed ((roots Y).S Y)) lower (rootMixed (force Y))
    (rootPair ((roots Y).S Y)) (zpair Y) (pairExtra Y) (fun _ _ => 0) 0 trace hR (zone_trace ha)
    (fun _ _ hij => valid_pair ha hb hij) (fun _ _ _ hij hjk => valid_triple ha hb hc hij hjk)
  exact
    have tc : triples lower = weighted5 sizes scores := triple_count scores
    have z : pairs (fun _ _ => 0) = 0 := by simp [pairs]
    by linarith only [step,tc,z,numeric_score,extra_nonpos hs hm]

end T20.Crossing

