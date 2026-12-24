import T20.SpokeChecks
import T20.SpokeEight
import T20.SpokeNine
import T20.SepBernGram
import T20.GeometryValSelection
namespace T20.Spoke
open Inner Valence CaseGeometry Separation Finset
noncomputable section

theorem trial_lower {Y : Config} {D : T20.Spoke.Data} {q γ μ : ℝ} (T : FanTrial Y D.d q)
    (hy : admissible Y) (hs : stationary Y) (hc : ∀ i j,i≠j → product Y i j≤0.778)
    (sz : 2≤D.d) (bal : T20.Spoke.Data.balanced D.d=true) (ok : Checks D D.d q γ μ) :
    (D.income:ℝ)/2^48 ≤ energy Y := by
  let σ := order T.pole T.selected
  let Z := Y∘σ
  have pole : σ 0=T.pole := (pole_order _ _ _).mpr rfl
  have notPole (j : I) (ne : j≠0) : T.pole≠σ j := fun e => ne ((pole_order _ _ _).mp e.symm)
  have bands (j : I) (ne : j≠0) : D.classes j=0 ↔ σ j∈T.selected := by
    have e := first_order T.away j
    rw [T.size] at e
    have no : order T.pole T.selected j≠T.pole := (notPole j ne).symm
    simp only [no,false_or] at e
    change kind D.d j=0 ↔ order T.pole T.selected j∈T.selected
    rw [e,kind,if_neg ne]; split <;> simp_all only [show (1:Cl)≠0 by decide,not_false_eq_true]
  have hadm : admissible Z := ⟨hy.1.comp σ.injective,fun i => hy.2 _⟩
  have cap (i j : I) (ne : i≠j) : gram Z i j≤0.778 := hc _ _ (σ.injective.ne ne)
  have main (i j k : I) (h : i<j) (g : j<k) :
      extraPrice T γ μ σ i j k ≤ D.slack (D.classes i) (D.classes j) (D.classes k)
        (gram Z i j) (gram Z i k) (gram Z j k) := by
    have feasible : Feasible (gram Z i j) (gram Z i k) (gram Z j k) := by
      have e := Bern.gram_det hadm i j k
      unfold Bern.det at e;unfold Feasible;linarith only [e]
    have limits (x y : I) (ne : x≠y) : Interval (-1) 0.778 (gram Z x y) :=
      ⟨gram_neg_one hadm x y,cap x y ne⟩
    rcases ordered_classes (d:=D.d) h g with ⟨hi,choice⟩|⟨hi,a,b,c⟩
    · subst i
      have jp := h.ne';have kp := (h.trans g).ne'
      have first (l : I) (picked : σ l∈T.selected) : Interval 0.2736 0.778 (gram Z 0 l) := by
        change Interval _ _ (product Y (σ 0) (σ l))
        rw [pole]; exact T.band _ picked
      have outside (l : I) (ne : l≠0) (other : D.classes l=1) :
          σ l∉T.selected ∧ Interval (-1) q (gram Z 0 l) := by
        have miss : σ l∉T.selected := fun pick => (show (1:Cl)≠0 by decide) (other.symm.trans ((bands _ ne).mpr pick))
        refine ⟨miss,gram_neg_one hadm _ _,?_⟩
        change product Y (σ 0) (σ l) ≤ q
        rw [pole];exact T.other _ (notPole l ne) miss
      rw [extraPrice,if_pos rfl,show D.classes 0=2 from kind_zero _]
      change (D.classes j=0 ∧ D.classes k=0) ∨ (D.classes j=0 ∧ D.classes k=1) ∨ (D.classes j=1 ∧ D.classes k=1) at choice
      rcases choice with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
      · have sj := (bands j jp).mp a
        have sk := (bands k kp).mp b
        have ne := σ.injective.ne g.ne
        simp only [cost,dif_pos sj,dif_pos sk,if_neg ne]
        change _ ≤ D.slack 2 0 0 (product Y (σ 0) (σ j)) (product Y (σ 0) (σ k)) (product Y (σ j) (σ k))
        change Feasible (product Y (σ 0) (σ j)) (product Y (σ 0) (σ k)) (product Y (σ j) (σ k)) at feasible
        rw [pole] at feasible ⊢
        exact spoke_pair T ok ⟨_,sj⟩ ⟨_,sk⟩ (fun eq => ne (congrArg Subtype.val eq)) (limits _ _ g.ne) feasible
      · obtain ⟨miss,hk⟩ := outside k kp b
        simp only [cost,dif_pos ((bands _ jp).mp a),dif_neg miss]
        exact ok.mixed _ _ _ (first j ((bands j jp).mp a)) hk (limits _ _ g.ne) feasible
      · obtain ⟨miss,hj⟩ := outside j jp a
        rw [cost,dif_neg miss]
        exact ok.outside _ _ _ hj (outside k kp b).2 (limits _ _ g.ne) feasible
    · unfold T20.Spoke.Data.classes
      rw [extraPrice,if_neg hi,T20.Spoke.Data.ordinary _ a b c]
      exact ok.ordinary _ _ _ (limits _ _ h.ne) (limits _ _ (h.trans g).ne) (limits _ _ g.ne) feasible
  have comparison := D.lower_sum Z ok.scalar bal hadm (stationarity hs σ) cap (extraPrice T γ μ σ) main
  have add := adjusted T γ μ ok.anglePos sz σ pole
  exact (le_trans (le_add_of_nonneg_right add) comparison).trans_eq (order_energy Y σ)

theorem valence_of_checks
    (eightOK : Checks eight 8 0.455 eightCount eightAngle)
    (nineOK : Checks nine 9 0.465 nineCount nineAngle) : ValenceComparisons := by
  constructor
  · intro Y hy hs hc T
    exact (by norm_num : (150.882234118:ℝ)=150882234118/10^9).trans_le
      (eightBudget.le.trans (trial_lower (D:=eight) T hy hs hc (by decide) eightBalanced eightOK))
  · intro Y hy hs hc T
    exact (by norm_num : (150.894565800:ℝ)=150894565800/10^9).trans_le
      (nineBudget.le.trans (trial_lower (D:=nine) T hy hs hc (by decide) nineBalanced nineOK))
#print axioms trial_lower
#print axioms valence_of_checks
end
end T20.Spoke
