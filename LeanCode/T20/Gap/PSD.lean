import T20.Gap.Data
import T20.Model
import CAP.PSD.Sound
import CAP.Enum.ListSound

/-! Check the three fixed endpoint budgets and all leading and
bordering rows of the full Gram matrices, using integer arithmetic. -/
namespace T20.Gap
open CAP.Enum
noncomputable section

def dimensions (w : Witness) : List Nat :=
  if w.force.length=11 then [13,13,12,11,10,9,8,7,6,5,4,3,2,2,2,2]
  else [15,15,14,13,12,11,10,9,8,7,6,5,4,3,2,2]
def ceiling : ℝ := 150.881568334

def accepted (w : Witness) : Bool :=
  (w.force.length == 11 || w.force.length == 13) && ((w.leg.length == 12 || w.leg.length == 16) &&
  ((w.blocks.map (fun b => b.par.n) == dimensions w) &&
  (decide (150881568334 * 2^52 < 1140 * w.bound * 10^9) &&
    allList (fun b => CAP.PSD.check b.par b.rows b.cols) w.blocks)))

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem checked : allList accepted witnesses = true := by decide +kernel

theorem inventory :
    witnesses.map Witness.endpoint = [25,50,75,100,-40,-20,5,25] ∧
    (witnesses.flatMap Witness.blocks).length = 128 := by decide +kernel

def bound (w : Witness) : ℝ := (w.bound : ℝ) / 2^52
def weight (w : Witness) (k : Nat) : ℝ := ((w.leg.getD k 0 : Nat) : ℝ) / 2^52
def τ (w : Witness) : ℝ := (w.tau : ℝ) / 2^52

def Block.matrix (b : Block) : Matrix (Fin b.par.n) (Fin b.par.n) ℝ :=
  ((1:ℝ)/2^53) • ((CAP.PSD.gram b.par b.rows).map (Int.cast : ℤ → ℝ))

theorem specification {w : Witness} (hw : w ∈ witnesses) :
    (w.force.length = 11 ∨ w.force.length = 13) ∧ (w.leg.length = 12 ∨ w.leg.length = 16) ∧
    (w.blocks.map fun b => b.par.n) = dimensions w ∧
    150881568334 * 2^52 < 1140 * w.bound * 10^9 ∧
    (∀ b ∈ w.blocks, CAP.PSD.check b.par b.rows b.cols = true) := by
  simpa only [accepted,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,
    allList_iff] using (allList_iff _ _).mp checked w hw

theorem positive {w : Witness} (hw : w ∈ witnesses) {b : Block}
    (hb : b ∈ w.blocks) : b.matrix.PosDef :=
  (CAP.PSD.check_sound b.par b.rows b.cols ((specification hw).2.2.2.2 b hb)).smul
    (by norm_num : (0:ℝ) < 1/2^53)

theorem positive_budget {w : Witness} (hw : w ∈ witnesses) :
    ceiling < 1140 * bound w :=
  have h1 : (150881568334:ℝ) * 2^52 < 1140 * (w.bound:ℝ) * 10^9 := by
    exact_mod_cast (specification hw).2.2.2.1
  have h2 := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<10^9) (by norm_num : (0:ℝ)<2^52)).mpr h1
  by simpa only [ceiling,bound,mul_div_assoc,show (150.881568334:ℝ)=150881568334/10^9 by norm_num] using h2

theorem weight_nonneg (w : Witness) (k : Nat) : 0 ≤ weight w k :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

end
#print axioms positive_budget
#print axioms positive
end T20.Gap
