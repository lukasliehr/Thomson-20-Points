import T20.NarrowBounds

namespace T20.Numeric
def PoleBPair (i j : ℕ) : Prop :=
  (i = 4 ∧ (j = 9 ∨ j = 11 ∨ j = 3)) ∨ (j = 4 ∧ (i = 9 ∨ i = 11 ∨ i = 3)) ∨
  (i = 13 ∧ (j = 0 ∨ j = 18 ∨ j = 8)) ∨ (j = 13 ∧ (i = 0 ∨ i = 18 ∨ i = 8))
instance (i j : ℕ) : Decidable (PoleBPair i j) := by unfold PoleBPair; infer_instance
private noncomputable def poleCheck (i j : ℕ) :=
  let t := gram (rows nominal i) (rows nominal j)
  decide (i = j ∨ PoleBPair i j) || t.ltTest (nominal 1) || (nominal 1).ltTest t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
theorem poleCells : (List.range 20).all (fun i => (List.range 20).all (poleCheck i)) = true := by decide +kernel

theorem narrowPoleProduct (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (i j : Fin 20) (hne : i ≠ j) (h : let p := fun k => narrow k (u k) (hu k)
      (gram (rows p i.val) (rows p j.val)).real = (p 1).real) : PoleBPair i.val j.val := by
  let p := fun k => narrow k (u k) (hu k)
  let t := gram (rows p i.val) (rows p j.val)
  let tn := gram (rows nominal i.val) (rows nominal j.val)
  have hp (k) : (p k).ball = (nominal k).ball := rfl
  have ht : t.ball = tn.ball := gramBall (rowsBall hp i.val) (rowsBall hp j.val)
  have hi := List.all_eq_true.mp poleCells i.val (List.mem_range.mpr i.isLt)
  have hc := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  change ((decide (i.val=j.val ∨ PoleBPair i.val j.val) || tn.ltTest (nominal 1)) || (nominal 1).ltTest tn) = true at hc
  rcases Bool.or_eq_true_iff.mp hc with h1|h2
  · rcases Bool.or_eq_true_iff.mp h1 with h1|h1
    · exact (of_decide_eq_true h1).resolve_left (fun e => hne (Fin.ext e))
    · have hh : t.ltTest (p 1) = true := by simpa only [Value.ltTest, Value.sub,ht,hp] using h1
      exact False.elim ((ne_of_lt (Value.lt_of_test _ _ hh)) h)
  · have hh : (p 1).ltTest t = true := by simpa only [Value.ltTest,Value.sub,ht,hp] using h2
    exact False.elim ((ne_of_gt (Value.lt_of_test _ _ hh)) h)

theorem poleProduct (p : Fin 3 → ℝ) (hp : ∀ i, |p i-seed i| ≤ 1/(10:ℝ)^104)
    (i j : Fin 20) (hne : i ≠ j) (h : inner ℝ (T20.conf p i) (T20.conf p j) = p 1) :
    PoleBPair i.val j.val := by
  obtain ⟨u,hu,hv⟩ := rootBoxParam p hp
  let v := fun i => narrow i (u i) (hu i)
  apply narrowPoleProduct u hu i j hne
  change (gram (rows v i.val) (rows v j.val)).real = (v 1).real
  rw [realGram, numericRows_eq_conf, numericRows_eq_conf]
  change inner ℝ (T20.conf (fun k => (v k).real) i) (T20.conf (fun k => (v k).real) j) = (v 1).real
  rw [show (fun k => (v k).real) = p from hv]
  first | exact h | exact h.trans (congrFun hv 1).symm
#print axioms poleProduct
end T20.Numeric
