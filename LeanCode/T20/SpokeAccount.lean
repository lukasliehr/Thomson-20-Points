import T20.SpokeData
noncomputable section
namespace T20.Spoke.Data
open T20.Inner T20.Separation Rank Finset
open T20.Valence
abbrev balanced := T20.Valence.Data.balanced
variable (D : T20.Spoke.Data) (Y : Config)
def classes (i : I) := kind D.d i

def roots : Roots where
  count := 13
  rank := 15
  amp := fun i m r j =>
    if i = j then 0 else D.amp (D.classes i) (D.classes j) m r (gram Y i j)

def weights (i j : I) := -D.weight (D.classes i) (D.classes j) (gram Y i j)
def corrected := (D.roots Y).S Y - mixedForce Y (D.weights Y)
def zpair (i j : I) := D.zone (D.classes i) (D.classes j) (gram Y i j)

def base (i j : I) := D.basic (D.classes i) (D.classes j) (gram Y i j)
def distributed (i j k : I) :=
  D.share (D.classes i) (D.classes j) (D.classes k) (gram Y i j)

def bound (i j k : I) := D.constant (D.classes i) (D.classes j) (D.classes k)

theorem zero : rootConst (D.corrected Y) = 0 := by
  simp [rootConst, corrected, roots, mixedForce, Roots.S]

theorem S_eq {i j k : I} (h : i ≠ j) (g : i ≠ k) :
    (D.roots Y).S Y i j k =
    D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [Roots.S, roots, if_neg h, if_neg g, angular]
  rfl

theorem pair_eq {i j : I} (h : i ≠ j) (ha : admissible Y) :
    rootPair (D.corrected Y) i j =
      (D.rad (edge (D.classes i) (D.classes j))).approx (gram Y i j) -
      (D.rad (edge (D.classes i) (D.classes j))).loss - D.base Y i j +
      (D.weight (D.classes i) (D.classes j) (gram Y i j) +
       D.weight (D.classes j) (D.classes i) (gram Y i j)) *
        (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ / 2 := by
  have e (a b) : (D.roots Y).S Y a a b = 0 := by simp [Roots.S, roots]
  have e' (a b) : (D.roots Y).S Y a b a = 0 := by simp [Roots.S, roots]
  have f (a b : I) : mixedForce Y (D.weights Y) a a b = 0 := by simp [mixedForce]
  simp only [rootPair, corrected, Pi.sub_apply, e, e', f, self_force,
    coincident ha _ h, coincident ha _ h.symm, D.S_eq Y h h, D.S_eq Y h.symm h.symm,
    weights, base, basic, norm_sub_rev (Y j) (Y i),
    show gram Y j i = gram Y i j from real_inner_comm _ _,
    show ∀ i, gram Y i i = 1 from fun i => by simp [gram,ha.2]]
  ring

theorem radial_le (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) {i j : I} (h : i < j) :
    D.base Y i j + rootPair (D.corrected Y) i j ≤ ‖Y i - Y j‖⁻¹ := by
  rw [D.pair_eq Y h.ne ha]
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hcl : D.classes j ≠ 2 := kind_ne D.d hj
  have hp := hv.radial (D.classes i) (D.classes j) (fun h => hcl h.2)
    (gram Y i j) ⟨gram_neg_one ha i j,hc i j h.ne⟩
  rw [rootlen ha] at hp
  linarith only [hp]

theorem term_le (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) {i j k : I}
    (h : i ≠ j) (g : i ≠ k) :
    D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  rw [corrected, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, D.S_eq Y h g, mixed_eq _ _ h, term]
  have ht := hv.inv (gram Y i k) ⟨gram_neg_one ha i k,hc _ _ g⟩
  rw [rootlen ha] at ht
  have hb : |D.weight (D.classes i) (D.classes j) (gram Y i j)| ≤
      norm1 (D.directed (D.classes i) (D.classes j)) :=
    scaled_bound _ (arg_abs ⟨gram_neg_one ha i j,hc _ _ h⟩)
  simpa only [weights, force, neg_mul, sub_neg_eq_add] using
    add_le_add_right (estimate (mixed_abs ha i j k) hb ht)
      (D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k))

def Z (i j : I) := D.zval (D.classes i) (D.classes j) (gram Y i j)
def T (i : I) := D.trace (D.classes i)

theorem Z_symm (i j : I) : D.Z Y i j = D.Z Y j i := by
  simp only [Z, zval, gram, real_inner_comm (Y i) (Y j), mul_comm]

theorem Z_diag (ha : admissible Y) (i : I) : D.Z Y i i = D.T i := by
  simp [Z, T, zval, trace, gram, ha.2, Zonal.wheel_one, sq]

theorem Z_pos (ha : admissible Y) : 0 ≤ ∑ i, ∑ j, D.Z Y i j := by
  simp only [Z,zval]
  rw [Packed.rotate_sum]
  refine sum_nonneg fun m _ => ?_
  rw [Packed.rotate_sum]
  exact sum_nonneg fun r _ => Zonal.wheel_psd m ha
    (fun i => D.zcol (D.classes i) m r)

theorem zone_pos (ha : admissible Y) : 0≤0+pairs (D.zpair Y) := by
  have hr := T20.Rank.Zonal.signed_charge (D.Z Y) D.T (D.Z_diag Y ha) (D.Z_pos Y ha)
  have sym (i j : I) : D.zpair Y i j = D.zpair Y j i := by
    change D.Z Y i j+(D.T i+D.T j)/38 = D.Z Y j i+(D.T j+D.T i)/38
    rw [D.Z_symm Y i j,add_comm (D.T i) (D.T j)]
  have eq := split_pair (D.zpair Y)
  have hr' : 0≤∑ i,∑ j,if i≠j then D.zpair Y i j else 0 := by
    simpa only [ite_not,zpair,zone,Z,T] using hr
  rw [eq] at hr'
  have : (fun i j => D.zpair Y i j+D.zpair Y j i) = (fun i j => D.zpair Y i j+D.zpair Y i j) :=
    funext fun i => funext fun j => congrArg (D.zpair Y i j+·) (sym j i)
  rw [this,pairs_add] at hr'
  linarith only [hr']
theorem picked {j : I} (hb : balanced D.d=true) (hj : j≠0) :
    (∑ k : I,if (0:I)≠k ∧ j≠k then (if D.classes k=0 then (1:ℝ) else 0) else 0) +
      (if D.classes j=0 then 1 else 0)=D.d := by
  unfold balanced at hb
  have h := of_decide_eq_true hb j hj
  exact_mod_cast h

theorem fifteen {i j : I} (hne : i ≠ j) (z : ℝ) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then z else 0) = 18*z := by
  rw [← Finset.sum_filter]
  have he : (univ.filter (fun k : I => i≠k ∧ j≠k))=others i j := by
    ext k
    simp [others,eq_comm,and_comm]
  rw [he]
  simp [others_card hne]

theorem balanced_coeff (hb : balanced D.d = true) {j : I} (hj : j ≠ 0) :
    (∑ k : I, if 0 ≠ k ∧ j ≠ k then D.coeff (D.classes j) (D.classes k) else 0) = 0 := by
  have h := D.picked hb hj
  simp only [coeff]
  have he (k : I) : (if 0 ≠ k ∧ j ≠ k then (if D.classes k = 0 then (18:ℝ) else 0) -
      (D.d - (if D.classes j = 0 then (1:ℝ) else 0)) else 0) =
      18 * (if 0 ≠ k ∧ j ≠ k then if D.classes k = 0 then (1:ℝ) else 0 else 0) -
      (if 0 ≠ k ∧ j ≠ k then D.d - (if D.classes j = 0 then (1:ℝ) else 0) else 0) :=
    by split_ifs <;> simp
  simp only [he, sum_sub_distrib, ← mul_sum, fifteen hj.symm]
  linarith only [h]

theorem split_sum (p : I → Prop) [DecidablePred p] (a : ℝ) (f : I → ℝ) :
    (∑ k, if p k then a - f k else 0) = (∑ k, if p k then a else 0) - (∑ k, if p k then f k else 0) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by split <;> simp

theorem from_pole (hb : balanced D.d = true) {j : I} (hj : j ≠ 0) :
    shareSum (D.distributed Y) 0 j = D.base Y 0 j - D.zpair Y 0 j := by
  have hp := D.balanced_coeff hb hj
  have h0 : D.classes 0 = 2 := kind_zero D.d
  simp only [shareSum, distributed, share, h0, if_true, base, zpair]
  have ht (p : Prop) [Decidable p] (x : ℝ) :
      (if p then x/18 else 0) = (if p then x else 0) / 18 := by split <;> simp
  have hm (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x*y else 0) = (if p then x else 0)*y := by split <;> simp
  simp only [ht, ← sum_div, split_sum, hm, ← sum_mul, fifteen hj.symm, hp]
  ring

theorem among (a b : ℝ) {i j : I} (h : i ≠ j) (h₁ : i ≠ 0) (h₂ : j ≠ 0) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) = a + 17*b := by
  have he (k : I) : (if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) =
      (if i ≠ k ∧ j ≠ k then b else 0) + if k=0 then a-b else 0 := by
    by_cases e : k = 0 <;> simp [e,h₁,h₂]
  simp only [he, sum_add_distrib, fifteen h, sum_ite_eq', mem_univ, if_true]
  ring

theorem others {i j : I} (h : i < j) (hi : i ≠ 0) :
    shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j := by
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hk (k : I) : D.classes k = 2 ↔ k = 0 :=
    if h : k = 0 then by simp [h,classes,kind_zero] else iff_of_false (kind_ne D.d h) h
  simp only [shareSum, distributed, share, hk, if_neg hi, among _ _ h.ne hi hj, base, zpair]
  ring

def income : ℕ := ∑ i : I, ∑ j : I, ∑ k : I, if i<j ∧ j<k then
  D.c (cas (D.classes i) (D.classes j) (D.classes k)) else 0
theorem income_eq : triples D.bound = (D.income:ℝ)/2^48 := by
  simp only [triples,income,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_div,ite_div,zero_div,bound,constant]
theorem ordinary {a b c : Cl} (ha : a ≠ 2) (hb : b ≠ 2) (hc : c ≠ 2) (u v w : ℝ) :
    D.slack a b c u v w = D.slack 1 1 1 u v w := by
  simp only [slack, constant, cas, share, basic, mixed, term, force, weight, directed, angular,
    amp, column, edge, if_neg ha, if_neg hb, if_neg hc, if_neg (by decide : (1:Cl) ≠ 2)]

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


theorem lower_sum (hv : D.Valid) (hb : balanced D.d=true) (ha : admissible Y)
    (hs : stationary Y) (hc : ∀ i j,i≠j → gram Y i j≤0.778) (extra : Triple)
    (proofs : ∀ i j k, i<j → j<k →
      extra i j k ≤ D.slack (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k)) :
    (D.income:ℝ)/2^48+triples extra ≤ energy Y := by
  have hp (i j : I) (h : i < j) : shareSum (D.distributed Y) i j +
      rootPair (D.corrected Y) i j + D.zpair Y i j ≤ ‖Y i - Y j‖⁻¹ + 0 + 0 := by
    have he : shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j :=
      if hi : i = 0 then by subst i; exact D.from_pole Y hb h.ne'
      else D.others Y h hi
    linarith only [he, D.radial_le Y hv ha hc h]
  let claim := fun i j k => D.bound i j k+extra i j k
  have ht (i j k : I) (h : i<j) (g : j<k) :
      claim i j k + rootMixed (D.corrected Y) i j k ≤
      D.distributed Y i j k + D.distributed Y i k j + D.distributed Y j k i + 0 := by
    have e := proofs i j k h g
    unfold slack at e
    dsimp only [claim,bound,distributed]
    linarith only [e,D.mixed_bound Y hv ha hc h g]
  have result := account (Y:=Y) (D.distributed Y) (rootMixed (D.corrected Y)) claim
    (fun _ _ _ => 0) (rootPair (D.corrected Y)) (D.zpair Y) (fun _ _ => 0) (fun _ _ => 0)
    (rootConst (D.corrected Y)) 0 (corrected_pos ha hs (D.roots Y) (D.weights Y))
    (D.zone_pos Y ha) hp ht
  simpa only [claim,triples_add,D.income_eq,D.zero Y,show pairs (fun _ _ => 0) = 0 by simp [pairs],
    show triples (fun _ _ _ => 0) = 0 by simp [triples],sub_zero,add_zero] using result
#print axioms lower_sum
end T20.Spoke.Data
