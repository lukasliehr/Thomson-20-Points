import T20.GridAngleCanonical
import T20.Grid.Bank64
import T20.FaceBinning
namespace T20.RankAngles
open GridAngle
noncomputable section
def evenPoint (i j k : ℕ) := i%2=0 ∧ j%2=0 ∧ k%2=0
instance (i j k) : Decidable (evenPoint i j k) := by unfold evenPoint; infer_instance
def matches128 (i j k w : ℕ) : Bool :=
  if evenPoint i j k then decide (w=canonical bank64 (i/2) (j/2) (k/2))
  else verified 32 i j k w
def sparseRow (i j row bits : ℕ) : Bool :=
  CAP.frcN bits fun b => CAP.frcN row fun r =>
    CAP.Enum.allBelow (fun k => !b.testBit k || matches128 i j k (cutWord r k)) 129
theorem from_sparse {i j row bits : ℕ} (h : sparseRow i j row bits=true) (k : Fin 129) (need : bits.testBit k.val=true) :
    matches128 i j k.val (cutWord row k.val)=true := by
  change CAP.Enum.allBelow (fun k => !bits.testBit k || matches128 i j k (cutWord row k)) 129=true at h
  have v := (CAP.Enum.allBelow_iff _ _).mp h k.val k.isLt
  simpa only [need,Bool.not_true,Bool.false_or] using v

def halfIdx (i : Fin 129) : Fin 65 := ⟨i.val/2,by have := i.isLt; omega⟩
theorem same_knot (i : Fin 129) (even : i.val%2=0) : knot 16 (halfIdx i).val=knot 32 i.val := by
  have q : ∀ i : Fin 129, i.val%2=0 → FaceBinning.qk 16 (halfIdx i).val=FaceBinning.qk 32 i.val := by decide +kernel
  simp only [←FaceBinning.grid_real,q i even]

theorem sound (bank : ∀ i j k : Fin 65, Bound (canonical bank64 i.val j.val k.val) (physical 16 i.val j.val k.val))
    {i j k : Fin 129} {w : ℕ} (h : matches128 i.val j.val k.val w=true) :
    Bound w (physical 32 i.val j.val k.val) := by
  unfold matches128 at h
  split at h
  · rename_i even
    rw [of_decide_eq_true h]
    have b := bank (halfIdx i) (halfIdx j) (halfIdx k)
    simp only [physical,same_knot i even.1,same_knot j even.2.1,same_knot k even.2.2] at b ⊢
    exact b
  · exact GridAngle.sound h
#print axioms sound
end
end T20.RankAngles
