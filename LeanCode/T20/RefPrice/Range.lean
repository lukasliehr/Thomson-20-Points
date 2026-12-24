import T20.RefPrice.Task
namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

def Fits (t : Task) (W : Certificate) := ∀ p : PairId,
  (W.single p).data.lo ≤ (domain t)[group p]!.1 ∧
  (domain t)[group p]!.2 ≤ (W.single p).data.hi

theorem inside {t : Task} {W : Certificate} {Y : Config} (fits : Fits t W)
    (box : InBox (domain t) Y) (p : PairId) : (W.single p).inside (raw Y p) := by
  have h := box _ _ (Circuit.forward p).1
  exact ⟨(Rat.cast_le.mpr (fits p).1).trans h.1,h.2.trans (Rat.cast_le.mpr (fits p).2)⟩

theorem pieces {t : Task} {W : Certificate} {Y : Config} (fits : Fits t W)
    (box : InBox (domain t) Y) : (W.total:ℝ)/10^24 ≤ W.sumPieces Y := by
  have good (p) := Single.normalized (inside fits box p)
  simp only [Certificate.total,Certificate.sumPieces,Int.cast_sum,sum_div]
  exact sum_le_sum fun i _ => (W.line i).term.bound (good _) (good _) (good _)

theorem single {t : Task} {W : Certificate} {Y : Config} (fits : Fits t W)
    (hy : admissible Y) (box : InBox (domain t) Y) :
    W.amount Y - (W.loss:ℝ)/10^24 ≤ energy Y := by
  simp only [Certificate.amount,Certificate.loss,energy,Int.cast_sum,sum_div,←sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with h
  · have b := Single.price (inside fits box (label i j))
    have eq : 2-2*raw Y (label i j) = ‖Y i-Y j‖^2 := by
      rw [raw,consistent i j h,norm_sub_sq_real,hy.2,hy.2]
      simp only [product]
      ring
    rw [eq,Real.sqrt_sq (norm_nonneg _)] at b
    exact b
  · simp

#print axioms pieces
#print axioms single
end
end T20.ReferenceStage.Price
