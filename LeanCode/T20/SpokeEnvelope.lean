import T20.SepBernRoot
import T20.SepBernTransfer
namespace T20.Bern.Spoke
open CAP CAP.Bernstein Finset
noncomputable section

/-- A downward coefficient envelope plus positive homogeneous mass. -/
def Encloses (P : Params) (X : ℕ) (u v : ℕ → ℝ) (value : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, X = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f ∧
    (∀ e,e < (P.n+1)*(P.n+1)*(P.n+1) → f e ≤ 2*P.A*cJ P.n e) ∧
    0<Jv P.n u v ∧ Phi (P.n+1) (hwω P.n u v) f ≤ ((P.A:ℝ)+value)*Jv P.n u v

private theorem move_bound {p q f g a t : ℝ} (ht : 0<t) (mass : t*q=p)
    (bound : t*g≤f) (hp : 0<p) (lim : f≤a*p) : 0<q ∧ g≤a*q := by
  subst p
  exact ⟨pos_of_mul_pos_right hp ht.le,le_of_mul_le_mul_left (by linarith only [bound,lim]) ht⟩

theorem descend (P : Params) (hp : Pre P) (a X : ℕ) {s : ℝ} {u v : ℕ → ℝ}
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) (bad : Encloses P X u v s) :
    if u (min a 2) ≤ v (min a 2) then
      (∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2))/2) b) ∧
      Encloses P (child P a 0 X) u (updR v (min a 2) ((v (min a 2) - u (min a 2))/2)) s
    else
      (∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b) ∧
      (∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2))/2) b) ∧
      Encloses P (child P a 1 X) (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2)-v (min a 2))/2)) s := by
  obtain ⟨f, hX, hf, hbad, hstrict⟩ := bad

  obtain ⟨hV, hn, hfit⟩ := hp
  have hV2 : 2 ^ (P.V - 1) ≤ 2 ^ P.V := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have ha2 : min a 2 ≤ 2 := Nat.min_le_right a 2
  have hfV : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → f e < 2 ^ P.V := fun e he =>
    lt_of_lt_of_le (entries_lt P ⟨hV, hn, hfit⟩ f hf e he) hV2
  have hf'V : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → f e / 2 ^ P.n < 2 ^ P.V := fun e he =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (hfV e he)
  have e0 : child P a 0 X = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
      (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => f e / 2 ^ P.n)) := by
    show half P.n (sel a (vs1 P) (vs2 P) (vs3 P)) (sel a (msk1 P) (msk2 P) (msk3 P)) (floorN P X) = _
    rw [hX, (geom P a).1, (geom P a).2, floorN_eq P hV hn f hfV, half_rep P.V P.n (min a 2) hV _ hf'V]
  have e1' : child P a 1 X = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
      (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => f e / 2 ^ P.n)) := by
    show halfR P.n (sel a (vs1 P) (vs2 P) (vs3 P)) (sel a (msk1 P) (msk2 P) (msk3 P)) (floorN P X) = _
    rw [hX, (geom P a).1, (geom P a).2, floorN_eq P hV hn f hfV, halfR_rep P.V P.n (min a 2) hV _ hf'V]
  -- the array and its floor
  have e2 : (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n)
      ≤ Phi (P.n + 1) (hwω P.n u v) f := by
    have h0 := Phi_mono (P.n + 1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv)
      (f := fun e => 2 ^ P.n * (f e / 2 ^ P.n)) (g := f) (fun e _ => Nat.mul_div_le (f e) (2 ^ P.n))
    rw [Phi_smul] at h0
    push_cast at h0
    exact h0
  have h2pos : (0 : ℝ) < 2 ^ P.n := by positivity
  split
  · rename_i huv
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e1 : Phi (P.n + 1) (hwω P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => f e / 2 ^ P.n))
        = Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n) := by
      rw [Phi_col2 P.n (min a 2) ha2]
      refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
      unfold hwω
      by_cases hb : b = min a 2
      · rw [hb, updR_self, updR_self, updR_self]
        have ea : ((1 : ℕ) : ℝ) * u (min a 2) + ((0 : ℕ) : ℝ) * ((v (min a 2) - u (min a 2)) / 2) = u (min a 2) := by
          push_cast
          ring
        have eb : ((1 : ℕ) : ℝ) * u (min a 2) + ((2 : ℕ) : ℝ) * ((v (min a 2) - u (min a 2)) / 2) = v (min a 2) := by
          push_cast
          ring
        rw [ea, eb]
      · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]
    have e3 : (2 : ℝ) ^ P.n * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v u _ (fun _ _ => rfl) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self]; ring)
    exact ⟨hv', _, e0, half_bound P.n (min a 2) P.A ha2 1 2 1 0 linP_half f hf,
      move_bound h2pos e3 (by rw [e1]; exact e2) hbad hstrict⟩
  · rename_i hnot
    have huv := le_of_not_ge hnot
    have hu' : ∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        exact hv _
      · rw [updR_ne _ _ _ _ hb]
        exact hu b
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e1 : Phi (P.n + 1) (hwω P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => f e / 2 ^ P.n))
        = Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n) := by
      rw [Phi_col2 P.n (min a 2) ha2]
      refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
      unfold hwω
      by_cases hb : b = min a 2
      · rw [hb, updR_self, updR_self, updR_self, updR_self]
        have ea : ((1 : ℕ) : ℝ) * v (min a 2) + ((2 : ℕ) : ℝ) * ((u (min a 2) - v (min a 2)) / 2) = u (min a 2) := by
          push_cast
          ring
        have eb : ((1 : ℕ) : ℝ) * v (min a 2) + ((0 : ℕ) : ℝ) * ((u (min a 2) - v (min a 2)) / 2) = v (min a 2) := by
          push_cast
          ring
        rw [ea, eb]
      · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]
    have e3 : (2 : ℝ) ^ P.n * Jv P.n (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v _ _ (fun b hb => updR_ne _ _ _ _ hb) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self, updR_self]; ring)
    exact ⟨hu', hv', _, e1', half_bound P.n (min a 2) P.A ha2 1 0 1 2 linP_halfR f hf,
      move_bound h2pos e3 (by rw [e1]; exact e2) hbad hstrict⟩

theorem root_encloses (P : Params) (Pp : ℕ) (h : rootOk P Pp = true) (x1 x2 x3 : ℝ)
    (t1 t2 t3 : ℝ)
    (e1 : P.q1 * x1 = P.c1 + P.w1 * t1 - P.o1)
    (e2 : P.q2 * x2 = P.c2 + P.w2 * t2 - P.o2)
    (e3 : P.q3 * x3 = P.c3 + P.w3 * t3 - P.o3)
    (unit : P.q1=1 ∧ P.q2=1 ∧ P.q3=1) :
    Encloses P (rootX P Pp)
      (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) (pEval P Pp x1 x2 x3) := by
  obtain ⟨⟨hV, hn, hfit⟩, hq1, hq2, hq3, hd, hb, hgP, hgN⟩ := rootOk_eq P Pp h
  obtain ⟨bP, bN, ⟨hXP, hbP⟩, ⟨hXN, hbN⟩, hPhi⟩ := root_rep P Pp hV hq1 hq2 hq3 hd hb
  have hF := fits_eq P hfit
  -- the two parts of the root are at most `A` times the binomial array
  have hAJ : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → P.A * cJ P.n e < 2 ^ (P.V - 1) := by
    intro e _
    calc P.A * cJ P.n e ≤ P.A * 2 ^ (3 * P.n) := Nat.mul_le_mul_left _ (cJ_le P.n e)
      _ ≤ (2 * P.A + P.th) * 2 ^ (3 * P.n) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ (P.V - 1) := hF
  have hAJeq : P.A * binomJ P = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (fun e => P.A * cJ P.n e) := by
    rw [binomJ_eq, ← packSum_mul]
  rw [hAJeq, hXP] at hgP
  rw [hAJeq, hXN] at hgN
  have gP := UniPos.geTest_sound P.V _ (fun e => P.A * cJ P.n e) bP hV hAJ
    (fun e he => lt_of_le_of_lt (hbP e he) hb) hgP
  have gN := UniPos.geTest_sound P.V _ (fun e => P.A * cJ P.n e) bN hV hAJ
    (fun e he => lt_of_le_of_lt (hbN e he) hb) hgN
  -- the array of the tree
  have hX : rootP P Pp + (P.A * binomJ P - rootN P Pp)
      = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (fun e => bP e + (P.A * cJ P.n e - bN e)) := by
    rw [hAJeq, hXP, hXN, packSum_sub P.V _ _ _ gN, ← packSum_add]
  have hbound : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) →
      bP e + (P.A * cJ P.n e - bN e) ≤ 2 * P.A * cJ P.n e := by
    intro e he
    have a1 := gP e he
    have a2 : P.A * cJ P.n e - bN e ≤ P.A * cJ P.n e := Nat.sub_le _ _
    have a3 : 2 * P.A * cJ P.n e = P.A * cJ P.n e + P.A * cJ P.n e := by ring
    omega
  have hJv : Jv P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) = 1 := by
    unfold Jv
    simp
  -- the weighted sum of the array of the tree
  have hsum : Phi (P.n + 1) (hwω P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
        (fun a => if a = 0 then t1 else if a = 1 then t2 else t3)) (fun e => bP e + (P.A * cJ P.n e - bN e))
      = (P.A : ℝ) + (Phi (P.n + 1) (hwω P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
          (fun a => if a = 0 then t1 else if a = 1 then t2 else t3)) bP
        - Phi (P.n + 1) (hwω P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
          (fun a => if a = 0 then t1 else if a = 1 then t2 else t3)) bN) := by
    rw [Phi_add, Phi_sub _ _ gN, Phi_smul, Phi_cJ]
    simp
    ring
  -- the substituted point
  have hU0 : subU P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 0 = P.q1 := by simp [subU]
  have hU1 : subU P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 1 = P.q2 := by simp [subU]
  have hU2 : subU P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 2 = P.q3 := by simp [subU]
  have hV0 : subV P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 0 = P.q1 * x1 := by
    rw [e1]
    simp [subV]
  have hV1 : subV P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 1 = P.q2 * x2 := by
    rw [e2]
    simp [subV]
  have hV2 : subV P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 2 = P.q3 * x3 := by
    rw [e3]
    simp [subV]
  have hQ : (0 : ℝ) < (P.q1 : ℝ) ^ P.n * (P.q2 : ℝ) ^ P.n * (P.q3 : ℝ) ^ P.n := by
    have a1 : (0 : ℝ) < P.q1 := by exact_mod_cast hq1
    have a2 : (0 : ℝ) < P.q2 := by exact_mod_cast hq2
    have a3 : (0 : ℝ) < P.q3 := by exact_mod_cast hq3
    positivity
  have hfin : ∑ e3 ∈ range (P.n + 1), ∑ e2 ∈ range (P.n + 1), ∑ e1 ∈ range (P.n + 1),
        (coef P Pp (e1 + (P.n + 1) * (e2 + (P.n + 1) * e3)) : ℝ)
          * (hw P.n (P.q1 : ℝ) (P.q1 * x1) e1 * hw P.n (P.q2 : ℝ) (P.q2 * x2) e2 * hw P.n (P.q3 : ℝ) (P.q3 * x3) e3)
      = (P.q1 : ℝ) ^ P.n * (P.q2 : ℝ) ^ P.n * (P.q3 : ℝ) ^ P.n * pEval P Pp x1 x2 x3 := by
    unfold pEval
    rw [mul_sum]
    refine sum_congr rfl fun e3 he3 => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e2 he2 => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e1 he1 => ?_
    rw [hw_scale P.n e1 (Nat.lt_succ_iff.mp (mem_range.mp he1)), hw_scale P.n e2 (Nat.lt_succ_iff.mp (mem_range.mp he2)),
      hw_scale P.n e3 (Nat.lt_succ_iff.mp (mem_range.mp he3))]
    ring

  refine ⟨_,hX,hbound,by rw [hJv]; norm_num,?_⟩
  rw [hJv,mul_one,hsum,hPhi,Phi_data,hU0,hU1,hU2,hV0,hV1,hV2,hfin]
  simp only [unit.1,unit.2.1,unit.2.2,Nat.cast_one,one_pow,mul_one,one_mul,le_refl]

theorem slim_encloses {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X x : ℕ} (hc : dominates P r X x = true)
    {u v : ℕ → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) {s : ℝ}
    (h : Encloses P X u v s) : Encloses (slim P r) x u v (s/r.scale) :=
  let ⟨f, he, hf, hmass, h₁⟩ := h
  let ⟨hx, hb⟩ := small_rep hr (Bool.and_eq_true_iff.mp hc).1
  have hcoords := coordinate_le hp hr hc f he hf
  have hphi := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv)
    (f := fun e => r.scale * slot r.width x e + P.A * cJ P.n e)
    (g := fun e => f e + r.scale*r.bias*cJ P.n e) hcoords
  have hp' : (0:ℝ) < r.scale := by exact_mod_cast hr.pos
  have hsize : (r.scale : ℝ) * Phi (P.n+1) (hwω P.n u v) (slot r.width x)
      + (P.A : ℝ)*Jv P.n u v ≤
      Phi (P.n+1) (hwω P.n u v) f + (r.scale : ℝ)*r.bias*Jv P.n u v := by
    simpa only [Phi_add, Phi_smul, Phi_cJ, Nat.cast_mul, Jv] using hphi
  have hw : Phi (P.n+1) (hwω P.n u v) (slot r.width x) ≤ ((r.bias:ℝ)+s/r.scale)*Jv P.n u v := by
    apply le_of_mul_le_mul_left _ hp'
    rw [←mul_assoc,mul_add,mul_div_cancel₀ _ hp'.ne']
    linarith only [hsize,h₁]
  ⟨_,hx,hb,hmass,hw⟩
#print axioms descend
#print axioms root_encloses
#print axioms slim_encloses
end
end T20.Bern.Spoke
