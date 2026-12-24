import T20.Independent12.MinimumStep
import T20.Independent12.SphereCensus
import T20.CensusReach18
import T20.CensusBank19

noncomputable section
namespace T20.PackedCensus
open Hull20 CensusAssociation

structure MinimumInputs : Prop where
  level18 : MinSpan bank18 bank19 18 371441 0 499656 Census.min18
  level19 : MinSpan bank19 bank20 19 33493 0 371441 Census.min19

theorem firstEighteen : MinReach bank18 18 499656 Census.min18 := by
  intro G m conn sep sz wt keep _
  exact archive18 (reduce_mesh 12 G m conn sep sz wt) m sz keep

theorem MinimumInputs.checked (p : MinimumInputs) : SphereCensus := by
  have r19 : MinReach bank19 19 371441 Census.min19 :=
    min_step (by decide) (by decide) (fun _ => CAP.slot_lt _ _ _) Census.contract19
      firstEighteen p.level18
  have r20 : MinReach bank20 20 33493 Census.h20 :=
    min_step (by decide) (by decide) (fun _ => CAP.slot_lt _ _ _) Census.contract20 r19 p.level19
  intro G m conn sep sz wt keep
  exact r20 G m conn sep sz wt keep keep
#print axioms MinimumInputs.checked
end T20.PackedCensus
