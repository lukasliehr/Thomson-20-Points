import T20.ReferencePairData
import T20.PenaltyBand

namespace T20.ReferenceHull
open Numeric
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- The bit for (i,j) of the graph6 key, with the first edge at the high end. -/
def sourceEdge (i j : Nat) : Bool :=
  let u := min i j
  let v := max i j
  i != j && Routing.terminal0.key.testBit (189 - (v*(v-1)/2+u))

theorem match_terminal : (sourceLabels.toList.Perm (List.range 20)) ∧
    (∀ i j : Fin 20, i < j →
      sourceEdge sourceLabels[i.val]! sourceLabels[j.val]! = decide (19 ≤ orbit i j) ∧
      (Numeric.contactMask i.val).testBit j.val = decide (20 ≤ orbit i j) ∧ orbit i j < 26) := by decide +kernel

/-- Every pair is reached from its stated representative, in each direction. -/
theorem orbit_expansion : motions.size = 12 ∧
    (∀ g : Fin 12, motions[g.val]!.toList.Perm (List.range 20)) ∧
    (∀ i j : Fin 20, i < j → let k := orbit i j
      let (a,b) := representatives[k]!
      (∀ g : Fin 12, orbit ((motions[g.val]! )[i.val]!) ((motions[g.val]! )[j.val]!) = k) ∧
      (∃ g : Fin 12, let x := (motions[g.val]! )[a]!; let y := (motions[g.val]! )[b]!
        min x y = i.val ∧ max x y = j.val) ∧
      (∃ g : Fin 12, let x := (motions[g.val]! )[i.val]!; let y := (motions[g.val]! )[j.val]!
        min x y = a ∧ max x y = b)) := by decide +kernel

def targetQ (k : Nat) : ℚ := (targetNumerators[k]! : ℚ) / 2^40

def agrees (rate : ℚ) (row : ℚ × ℚ × ℚ) (t : ℚ) : Prop :=
  row = (-rate*t^2, 2*rate*t, -rate)

instance (r : ℚ) (row : ℚ × ℚ × ℚ) (t : ℚ) : Decidable (agrees r row t) :=
  inferInstanceAs (Decidable (row = _))

theorem extra_factors : ∀ k : Fin 26,
    agrees (3/10000) a45Extra[k.val]! (targetQ k) ∧
    agrees (2/10000) r8cExtra[k.val]! (targetQ k) := by decide +kernel

/-- Signed rational input to the certified enclosure arithmetic. -/
def signed (x : ℤ) (d : ℕ) : Value :=
  if x < 0 then (Value.nat 0).sub (Value.rat x.natAbs d) else Value.rat x.natAbs d

def tval (i j : Nat) := signed (targetNumerators[orbit i j]!) (2^40)
def center (i j : Nat) := signed (centerNumerators[orbit i j]!) (10^12)

private def closeCheck (i j : Nat) : Bool :=
  let ref := gram (referencePoint i) (referencePoint j)
  let tol := Value.rat 1 (10^11)
  [tval i j, center i j].all fun x => (ref.sub tol).ltTest x && x.ltTest (ref.add tol)

private theorem all_close : (List.range 20).all (fun i => (List.range 20).all
    (fun j => decide (j ≤ i) || closeCheck i j)) = true := by decide +kernel

theorem coord_close (i j : Fin 20) (h : i<j) (x : Value)
    (hx : x ∈ [tval i j, center i j]) :
    |x.real - inner ℝ (referenceConfig i) (referenceConfig j)| ≤ 1/(10:ℝ)^11 := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp all_close i.val (List.mem_range.mpr i.isLt))
    j.val (List.mem_range.mpr j.isLt)
  have hh : decide (j.val ≤ i.val) = false := decide_eq_false (not_le_of_gt h)
  simp only [hh,Bool.false_or,closeCheck,List.all_eq_true] at hc
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp (hc x hx)
  have h₁ := Value.lt_of_test _ _ hl
  have h₂ := Value.lt_of_test _ _ hu
  simp only [Value.sub,Value.add,Value.rat,realGram,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one] at h₁ h₂
  exact abs_le.mpr ⟨by change -(1/(10:ℝ)^11) ≤ x.real - inner ℝ (vec _) (vec _); linarith only [h₁],
    by change x.real - inner ℝ (vec _) (vec _) ≤ 1/(10:ℝ)^11; linarith only [h₂]⟩

def target : Local.GramSpace := WithLp.toLp 2 (fun a : Fin 20 × Fin 20 =>
  if a.1 < a.2 then (tval a.1 a.2).real else 0)

theorem target_close : ‖target-Local.gramVector referenceConfig‖ < 1/(10:ℝ)^9 := by
  have hentry (a : Fin 20 × Fin 20) :
      ((target-Local.gramVector referenceConfig) a)^2 ≤ (1/(10:ℝ)^11)^2 := by
    by_cases h : a.1 < a.2
    · simpa [target,Local.gramVector,PiLp.sub_apply,h] using
        (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ 1/(10:ℝ)^11)).mpr
          (coord_close a.1 a.2 h (tval a.1 a.2) (by simp))
    · simp [target,Local.gramVector,PiLp.sub_apply,h]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_le_sum fun a _ => hentry a).trans_lt (by norm_num)

#print axioms match_terminal
#print axioms orbit_expansion
#print axioms extra_factors
#print axioms target_close
end
end T20.ReferenceHull
