import T20.FaceNonedgeColumns
import T20.PairBernComplete
namespace T20.FaceNonedge
noncomputable section
open Finset T20.Pair.Bern

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem same_depth_five : ∀ (s : Fin 12) (l : Fin 7), col s l = (Pair.tables 5)[7*s.val+l.val]! := by decide +kernel

private def index (k : Fin 32) (j : Fin 14) : Fin 448 := finProdFinEquiv (k,j)
private theorem at_index (s : Fin 12) (k : Fin 32) (j : Fin 14) (l : Fin 7) :
    entry s (index k j) l = qdigit ((Pair.tables 5)[7*s.val+l.val]!) k.val j.val := by
  rw [← all_bind s l (index k j),same_depth_five]
  unfold index qdigit
  rw [show (finProdFinEquiv (k,j)).val = 14*k.val+j.val by change j.val+14*k.val=_; omega]

private def extend (k : Fin 32) (w : Fin 14 → ℝ) (a : Fin 448) :=
  let p : Fin 32 × Fin 14 := finProdFinEquiv.symm a
  if p.1=k then w p.2 else 0
private theorem extend_sum (k : Fin 32) (w : Fin 14 → ℝ) (f : Fin 448 → ℝ) :
    ∑ a, extend k w a * f a = ∑ j, w j * f (index k j) := by
  rw [← (finProdFinEquiv : Fin 32 × Fin 14 ≃ Fin 448).sum_comp (fun a => extend k w a * f a),Fintype.sum_prod_type]
  simp only [extend,Equiv.symm_apply_apply,ite_mul,zero_mul,← sum_ite_irrel]
  simp [index]

/-- A single distribution on the 448 stored rows simultaneously transports all
signed linear combinations from the raw coefficient table to physical values. -/
theorem radial_rows (s : Fin 12) (t r : ℝ)
    (lo : ((productBand s).1:ℝ) ≤ t) (hi : t ≤ ((productBand s).2:ℝ)) (nn : 0 ≤ r) (ch : r^2=2-2*t) :
    ∃ w : Fin 448 → ℝ, (∀ j, 0≤w j) ∧ ∑ j,w j=1 ∧ ∀ g : Fin 7 → ℤ,
      (∑ j, w j * (∑ l, (g l:ℝ)*(entry s j l:ℝ) + ∑ l, ((min 0 (g l):ℤ):ℝ))) ≤
        ∑ l, (g l:ℝ)*(2^26*(numerator l r/r)) := by
  obtain ⟨k,hk,⟨M⟩⟩ := verified_model 5 s (by decide) (by decide) t r lo hi nn ch
  let z : Fin 32 := ⟨k,hk⟩
  refine ⟨extend z M.weight,fun j => ?_,?_,?_⟩
  · dsimp only [extend]; split <;> first | exact M.nonneg _ | exact le_rfl
  · simpa using (extend_sum z M.weight (fun _ => 1)).trans (by simpa using M.total)
  · intro g
    rw [extend_sum]
    calc
      _ ≤ ∑ j, M.weight j * (∑ l, (g l:ℝ)*M.coeff l j) := by
        apply sum_le_sum; intro j _
        apply mul_le_mul_of_nonneg_left _ (M.nonneg j)
        rw [← sum_add_distrib]
        apply sum_le_sum; intro l _
        rw [at_index]; exact PairFloor.signedLower (g l) _ _ (M.lower l j) (M.upper l j).le
      _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => by rw [← M.average l,mul_sum]; exact sum_congr rfl fun j _ => by ring
#print axioms radial_rows
end
end T20.FaceNonedge
