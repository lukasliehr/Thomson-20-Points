import T20.CensusCompactFuse
import T20.CensusFusedSound
import T20.CensusNarrowLanes
namespace T20.PackedCensus.Fused
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
set_option exponentiation.threshold 2000
theorem nonpadding (g : Nat) : laneGraph 24 (CAP.slot 512 g 0)=laneGraph 24 g := by
  funext i j
  change (CAP.slot 512 g 0).testBit (24*i.val+j.val) = _
  rw [cap_slot_bit (by have := i.isLt;have := j.isLt;omega)]
  simp [laneGraph]

theorem routed_eq : routed512 = Lanes512.run := by
  have layers : stages512=Lanes512.layers := rfl
  funext n g c
  unfold routed512 Lanes512.run
  rw [layers,Thin.sequence_eq]

theorem narrow_group {dst : Nat → Nat} {g n jobs base len} (h : group routed512 512 dst g n jobs base len=true)
    (j : Nat) (hj : j<len) : Batch.Matched dst g n jobs (base+j) := by
  rw [group_spec,Nat.beq_eq,routed_eq] at h
  have bound (i) : C jobs i < 2^512 := (Nat.shiftRight_le _ _).trans_lt ((CAP.slot_lt 160 jobs i).trans_le (by decide))
  have x := Lanes512.route_sound (f:=fun i => S 512 g n jobs (base+i)) (t:=fun i => T 512 dst jobs (base+i))
    (c:=fun i => C jobs (base+i)) (fun _ _ => CAP.slot_lt _ _ _) (fun _ _ => CAP.slot_lt _ _ _) (fun i _ => bound _) h j hj
  change Same (laneGraph 24 (dst (Thin.idx (Thin.job jobs (base+j))))) (laneGraph 24 (Thin.parentCut g n (Thin.job jobs (base+j))))
  simpa only [S,T,nonpadding] using x

theorem at_slice {f total} (ok : allSlices 64 f total=true) {j} (hj : j<total) :
    f (j/64*64) (min 64 (total-j/64*64))=true := by
  unfold allSlices at ok
  have t := (allBelow_iff _ _).mp ok (j/64) (by omega)
  rw [force_apply] at t
  exact t
theorem matches_sound {dst : Nat → Nat} {g n jobs total} (ok : matchBatch dst g n jobs total=true) :
    ∀ j<total, Batch.Matched dst g n jobs j := by
  intro j hj
  have m := at_slice (f:=group routed512 512 dst g n jobs) (total:=total) ok hj
  have eq := narrow_group (dst:=dst) (g:=g) (n:=n) (jobs:=jobs) (base:=j/64*64) (len:=min 64 (total-j/64*64)) m (j%64) (by omega)
  rwa [show j/64*64+j%64=j by omega] at eq
#print axioms matches_sound
end
end T20.PackedCensus.Fused
