import T20.RefPrice.Range
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

def ledger (t : Task) (W : Certificate) (D : Matrices) :=
  fee t ≤ ((W.total:ℚ) - W.loss)/10^24 - (D.cost:ℚ)/2^92

def pairs (t : Task) (W : Certificate) (D : Matrices) : Prop :=
  ∀ Y : Config, admissible Y → ∀ p : PairId,
    Circuit.predicted W Y p + adjust t (group p) (raw Y p) = (D.factors W Y).two Y p

theorem sum_pairs {t W D} (ok : pairs t W D) {Y : Config} (hy : admissible Y) :
    W.amount Y + (correction t Y - bonus t Y) = ∑ p,(D.factors W Y).two Y p := by
  rw [Circuit.amount_sum,←adjust_sum,←sum_add_distrib]
  exact sum_congr rfl fun p _ => ok Y hy p

theorem account {t W D} {Y : Config}
    (bounds : Fits t W) (cost : ledger t W D) (algebra : pairs t W D)
    (hy : admissible Y) (box : InBox (domain t) Y)
    (summed : W.sumPieces Y ≤ ∑ j,(D.factors W Y).three Y j) :
    (fee t:ℝ) + bonus t Y ≤ energy Y + correction t Y := by
  have objective := (D.factors W Y).balance hy
  rw [Matrices.diagonal_eq D W hy,←sum_pairs algebra hy] at objective
  have q := (Rat.cast_le (K:=ℝ)).mpr cost
  push_cast at q
  linarith only [q,objective,pieces bounds box,single bounds hy box,summed]

/-- Each instance uses a single assignment of coefficients and support weights. -/
def Witness (t : Task) : Prop :=
  ∃ W D, Fits t W ∧ ledger t W D ∧ pairs t W D ∧
    ∀ Y : Config, admissible Y → Hull mask0 Y → InBox (domain t) (Y ∘ sourcePerm) →
      W.sumPieces (Y ∘ sourcePerm) ≤
        ∑ j,(D.factors W (Y ∘ sourcePerm)).three (Y ∘ sourcePerm) j

theorem priced {t : Task} (h : Witness t) {Y : Config} (hy : admissible Y) (hull : Hull mask0 Y)
    (box : InBox (domain t) (Y ∘ sourcePerm)) :
    (fee t:ℝ) + bonus t (Y ∘ sourcePerm) ≤ energy Y + correction t (Y ∘ sourcePerm) := by
  obtain ⟨W,D,b,c,p,e⟩ := h
  have hZ : admissible (Y ∘ sourcePerm) :=
    ⟨hy.1.comp sourcePerm.injective,fun i => hy.2 (sourcePerm i)⟩
  have eq : energy (Y ∘ sourcePerm) = energy Y :=
    energy_congruent ⟨LinearIsometryEquiv.refl ℝ V,sourcePerm,fun _ => rfl⟩
  rw [←eq]
  exact account b c p hZ box (e _ hy hull box)

#print axioms account
#print axioms priced
end
end T20.ReferenceStage.Price
