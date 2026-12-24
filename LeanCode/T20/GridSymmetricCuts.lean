import T20.GridFastCells
import T20.AngleAllLevels
namespace T20.FineCells
open CertRange AngleCells
noncomputable section
private theorem range_mul_comm (a b : R) : a.mul b=b.mul a := by
  unfold R.mul
  congr 1 <;> ac_rfl

theorem budget_swap (sign : Bool) (u v w : R) (r : ℚ) :
    budget sign u w v r = budget sign u v w r := by
  unfold budget AngleCurvature.primaryBound
  rw [range_mul_comm w v]
  ring

def mirror (p : Fin 8) : Fin 8 := ![0,1,4,5,2,3,6,7] p
theorem det_swap {u v w : R} {r : ℚ} (h : detPass u v w r) : detPass u w v r := by
  refine ⟨h.1,fun p => ?_⟩
  have eq : cornerD u w v p = cornerD u v w (mirror p) := by
    fin_cases p <;> dsimp [cornerD,endpoint,mirror,dpoly,Nat.testBit] <;> ring
  rw [eq]; exact h.2 _

def nextAxis (a : Fin 3) : Fin 3 := a+1
def flipAxis (a : Fin 3) : Fin 3 := ![0,2,1] a
def loss (m j k d : ℕ) (neg : Bool) (a : Fin 3) := field m j k ((if neg then 4 else 1)+a.val) d
def sameFields (m j k d r j' k' d' r' : ℕ) (p : Fin 3 → Fin 3) : Prop :=
  field m j k 0 d=field m j' k' 0 d' ∧ recip m j k r=recip m j' k' r' ∧
    ∀ n : Bool, ∀ a : Fin 3, loss m j' k' d' n a=loss m j k d n (p a)
instance (m j k d r j' k' d' r' p) : Decidable (sameFields m j k d r j' k' d' r' p) := by unfold sameFields; infer_instance

theorem rotate_cut {m i j k d r d' r' : ℕ} (h : angular m i j k d r)
    (fields : sameFields m j k d r k i d' r' nextAxis) : angular m j k i d' r' := by
  intro active
  obtain ⟨hd,hr,hl⟩ := fields
  obtain ⟨g,cuts⟩ := h (hd.symm ▸ active)
  refine ⟨hr ▸ det_rotate g,fun a n => ?_⟩
  have cut := cuts (nextAxis a) n
  change _ ≤ (loss m k i d' n a:ℚ)
  rw [hl,←hr]
  fin_cases a <;> exact cut

theorem flip_cut {m i j k d r d' r' : ℕ} (h : angular m i j k d r)
    (fields : sameFields m j k d r k j d' r' flipAxis) : angular m i k j d' r' := by
  intro active
  obtain ⟨hd,hr,hl⟩ := fields
  obtain ⟨g,cuts⟩ := h (hd.symm ▸ active)
  refine ⟨hr ▸ det_swap g,fun a n => ?_⟩
  have cut := cuts (flipAxis a) n
  change _ ≤ (loss m k j d' n a:ℚ)
  rw [hl,←hr]
  fin_cases a <;>
    first | exact (budget_swap n _ _ _ _).le.trans cut

theorem sorted_cover {α : Type*} [LinearOrder α] (P : α → α → α → Prop)
    (sorted : ∀ i j k, i ≤ j → j ≤ k → P i j k)
    (rot : ∀ i j k, P i j k → P j k i) (sw : ∀ i j k, P i j k → P i k j) (i j k : α) : P i j k := by
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact sorted i j k ij jk
    · rcases le_total i k with ik|ki
      · exact sw _ _ _ (sorted i k j ik kj)
      · exact rot _ _ _ (sorted k i j ki ij)
  · rcases le_total i k with ik|ki
    · exact sw _ _ _ (rot _ _ _ (sorted j i k ji ik))
    · rcases le_total j k with jk|kj
      · exact rot _ _ _ (rot _ _ _ (sorted j k i jk ki))
      · exact sw _ _ _ (rot _ _ _ (rot _ _ _ (sorted k j i kj ji)))
#print axioms rotate_cut
#print axioms flip_cut
end
end T20.FineCells
