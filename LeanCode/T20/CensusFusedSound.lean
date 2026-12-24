import T20.CensusFusedCore
import T20.CensusThinBridge
namespace T20.PackedCensus.Fused
open CAP T20.Hull20 T20.CensusAssociation
noncomputable section
set_option maxHeartbeats 35000
set_option exponentiation.threshold 4000

def finish (width base k : Nat) (f : Nat → Nat) (seed : Nat) :=
  CAP.packSum width k (fun i => f (base+i)) + seed * 2^(width*k)

theorem push (width base k : Nat) (f : Nat → Nat) (seed : Nat) :
    finish width base k f (append width seed (f (base+k))) = finish width base (k+1) f seed := by
  change CAP.packSum width k _ + ((seed <<< width)+f (base+k))*2^(width*k) = CAP.packSum width (k+1) _ + seed*2^(width*(k+1))
  simp only [CAP.packSum,Finset.sum_range_succ,Nat.shiftLeft_eq,Nat.mul_succ,Nat.pow_add]
  ring

def S (w g n jobs : Nat) (j : Nat) := CAP.slot w (Thin.parentCut g n (Thin.job jobs j)) 0
def T (w : Nat) (dst : Nat → Nat) (jobs : Nat) (j : Nat) := CAP.slot w (dst (Thin.idx (Thin.job jobs j))) 0
def C (jobs j : Nat) := Nat.shiftRight (Thin.job jobs j) 65

theorem accum_spec (perm : Nat → Nat → Nat → Nat) (w : Nat) (dst : Nat → Nat) (g n jobs base len k a b c : Nat) :
    collect perm w dst g n jobs base len k a b c =
    Nat.beq (perm len (finish w base k (S w g n jobs) a) (finish w base k (C jobs) c))
      (finish w base k (T w dst jobs) b) := by
  induction k generalizing a b c with
  | zero => simp only [collect,force_apply,finish,CAP.packSum_zero,Nat.mul_zero,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
  | succ k ih =>
    rw [collect,force_apply,ih]
    change Nat.beq (perm len (finish w base k (S w g n jobs) (append w a (S w g n jobs (base+k))))
      (finish w base k (C jobs) (append w c (C jobs (base+k)))))
      (finish w base k (T w dst jobs) (append w b (T w dst jobs (base+k)))) = _
    rw [push,push,push]

theorem group_spec (perm : Nat → Nat → Nat → Nat) (w : Nat) (dst : Nat → Nat) (g n jobs base len : Nat) :
    group perm w dst g n jobs base len = Nat.beq
      (perm len (CAP.packSum w len (fun i => S w g n jobs (base+i))) (CAP.packSum w len (fun i => C jobs (base+i))))
      (CAP.packSum w len (fun i => T w dst jobs (base+i))) := by
  rw [group,accum_spec];simp only [finish,Nat.zero_mul,Nat.add_zero]

theorem group1024_sound {dst : Nat → Nat} {g n jobs base len : Nat} (h : group Thin.run 1024 dst g n jobs base len=true)
    (j : Nat) (hj : j<len) : Batch.Matched dst g n jobs (base+j) := by
  rw [group_spec,Nat.beq_eq,Thin.run_eq] at h
  have hc (i) : C jobs i < 2^1024 :=
    (Nat.shiftRight_le _ _).trans_lt ((CAP.slot_lt 160 jobs i).trans_le (by decide))
  have t := Lanes.route_sound (f:=fun i => S 1024 g n jobs (base+i)) (t:=fun i => T 1024 dst jobs (base+i)) (c:=fun i => C jobs (base+i))
    (fun _ _ => CAP.slot_lt _ _ _) (fun _ _ => CAP.slot_lt _ _ _) (fun i _ => hc _) h j hj
  change Same (laneGraph 24 (Batch.clip _)) (laneGraph 24 (Batch.clip _)) at t
  change Same (laneGraph 24 (dst (Thin.idx (Thin.job jobs (base+j))))) (laneGraph 24 (Thin.parentCut g n (Thin.job jobs (base+j))))
  simpa only [Batch.clip_graph] using t
end
end T20.PackedCensus.Fused
