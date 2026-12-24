import T20.SpokeCost
namespace T20.Spoke
open CaseGeometry Valence Inner Finset Separation
noncomputable section
variable {Y : Config} {d : ℕ} {q : ℝ}

def extraPrice (T : FanTrial Y d q) (γ μ : ℝ) (σ : Equiv.Perm I) : Triple :=
  fun i j k => if i=0 then cost T γ μ (σ j) (σ k) else 0

theorem adjusted (T : FanTrial Y d q) (γ μ : ℝ) (μ0 : 0≤μ) (sz : 2≤d)
    (σ : Equiv.Perm I) (hold : σ 0=T.pole) : 0≤triples (extraPrice T γ μ σ) := by
  let f (i j : I) := cost T γ μ (σ i) (σ j)
  have diag (i : I) : f i i=0 := by simp [f,cost]
  have h := sum_diag_cross univ f
  simp only [diag,sum_const_zero,zero_add] at h
  have symm (i j) : f j i=f i j := cost_symm _ _ _ _ _
  have s (j : I) : (∑ k,f j k)=∑ k,cost T γ μ (σ j) k := Equiv.sum_comp σ (cost T γ μ (σ j))
  have pos : 0≤∑ j,∑ k,f j k := by
    simp_rw [s]
    rw [Equiv.sum_comp σ (fun j => ∑ k,cost T γ μ j k)]
    exact all_cost T γ μ μ0 sz
  have tot : (∑ j,∑ k, if j<k then f j k + f k j else 0)=2*triples (extraPrice T γ μ σ) := by
    have reduce (i : I) : (∑ j,∑ k, if i<j ∧ j<k then extraPrice T γ μ σ i j k else 0) =
        if i=0 then ∑ j,∑ k, if j<k then f j k else 0 else 0 := by
      by_cases z : i=0
      · subst i;rw [if_pos rfl]
        apply sum_congr rfl;intro j _
        by_cases hj : j=0
        · subst j;simp [f,cost,hold,T.away]
        · have p := lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj)
          simp only [extraPrice,p,true_and,if_true,f]
      · simp [extraPrice,z]
    unfold triples
    simp_rw [reduce]
    rw [sum_ite_eq',if_pos (mem_univ 0),Finset.mul_sum]
    apply sum_congr rfl;intro j _
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro k _
    rw [symm j k];split <;> ring
  linarith only [pos,h,tot]

def Feasible (u v w : ℝ) := 0 ≤ 1-u^2-v^2-w^2+2*u*v*w
def Interval (a b x : ℝ) := a≤x ∧ x≤b

structure Tensors (D : Spoke.Data) (d : ℕ) (q γ μ : ℝ) : Prop where
  consecutive : ∀ u v w, Interval 0.2736 0.778 u → Interval 0.2736 0.778 v → Interval (-1) 0.778 w →
    Feasible u v w → (d=8 → 0 ≤ supportPoly w v u 0.798) →
    unitCredit d γ μ - (γ+μ*angle w u v) ≤ D.slack 2 0 0 u v w
  separated : ∀ u v w, Interval 0.2736 0.778 u → Interval 0.2736 0.778 v → Interval (-1) q w →
    Feasible u v w → unitCredit d γ μ ≤ D.slack 2 0 0 u v w
  mixed : ∀ u v w, Interval 0.2736 0.778 u → Interval (-1) q v → Interval (-1) 0.778 w →
    Feasible u v w → 0 ≤ D.slack 2 0 1 u v w
  outside : ∀ u v w, Interval (-1) q u → Interval (-1) q v → Interval (-1) 0.778 w →
    Feasible u v w → 0 ≤ D.slack 2 1 1 u v w
  ordinary : ∀ u v w, Interval (-1) 0.778 u → Interval (-1) 0.778 v → Interval (-1) 0.778 w →
    Feasible u v w → 0 ≤ D.slack 1 1 1 u v w

structure Checks (D : Spoke.Data) (d : ℕ) (q γ μ : ℝ) : Prop extends Tensors D d q γ μ where
  scalar : D.Valid
  anglePos : 0≤μ

theorem spoke_pair {D : Spoke.Data} {γ μ : ℝ} (T : FanTrial Y d q) (ok : Checks D d q γ μ)
    (j k : T.selected) (diff : j≠k) (band : Interval (-1) 0.778 (product Y j k))
    (feas : Feasible (product Y T.pole j) (product Y T.pole k) (product Y j k)) :
    score T γ μ j k ≤ D.slack 2 0 0 (product Y T.pole j) (product Y T.pole k) (product Y j k) := by
  have applySide := ok.consecutive _ _ _ (T.band j j.2) (T.band k k.2) band feas
  have far := ok.separated _ _ (product Y j k) (T.band j j.2) (T.band k k.2)
  unfold score
  by_cases forward : T.next j=k
  · have no : T.next k≠j := fun e => T.skips j (by rw [forward,e])
    rw [if_pos forward,if_neg no,sub_zero]
    exact applySide (fun eight => by rw [←forward];exact T.support eight j)
  · rw [if_neg forward,sub_zero]
    by_cases reverse : T.next k=j
    · rw [if_pos reverse]
      have e : spokeAngle Y T.pole k j=angle (product Y j k) (product Y T.pole j) (product Y T.pole k) := by
        unfold spokeAngle angle
        rw [show product Y k j=product Y j k from real_inner_comm _ _,mul_comm (product Y T.pole k) (product Y T.pole j),
          mul_comm (1-(product Y T.pole k)^2)]
      rw [e]
      apply applySide
      intro eight
      have supp := T.support eight k
      rw [reverse,show product Y k j=product Y j k from real_inner_comm _ _] at supp
      unfold supportPoly at supp ⊢
      convert supp using 1 <;> ring
    · rw [if_neg reverse,sub_zero]
      exact far ⟨band.1,T.nonconsecutive j k diff forward reverse⟩ feas
#print axioms adjusted
#print axioms spoke_pair
end
end T20.Spoke
