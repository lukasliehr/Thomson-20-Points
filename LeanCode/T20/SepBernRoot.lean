import T20.SepBernLeaf

/-!
# A08. From paired packed arrays to the constrained real polynomial
The representation equalities below are adapted from the proof of
CAP.Bernstein.root_sound. Shared homogeneous coordinates make the slack and
the negative determinant select identical children at every split.
-/
namespace T20.Bern
open CAP CAP.Bernstein Finset
theorem root_bad (P : Params) (Pp : ℕ) (h : rootOk P Pp = true) (x1 x2 x3 : ℝ)
    (t1 t2 t3 : ℝ)
    (e1 : P.q1 * x1 = P.c1 + P.w1 * t1 - P.o1)
    (e2 : P.q2 * x2 = P.c2 + P.w2 * t2 - P.o2)
    (e3 : P.q3 * x3 = P.c3 + P.w3 * t3 - P.o3)
    (s : Bool) (hne : pEval P Pp x1 x2 x3 ≤ 0) (hst : s = true → pEval P Pp x1 x2 x3 < 0) :
    Bad P (rootX P Pp)
      (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) s := by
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

  refine ⟨_, hX, hbound, ?_⟩
  rw [hJv, mul_one, hsum, hPhi, Phi_data, hU0, hU1, hU2, hV0, hV1, hV2, hfin]
  exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hQ.le hne),
    fun he => add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hQ (hst he))⟩

end T20.Bern
