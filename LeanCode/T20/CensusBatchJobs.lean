import T20.CensusLaneSound
import T20.CensusSpan
namespace T20.PackedCensus.Batch
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
set_option exponentiation.threshold 4000

def field (w off mask : Nat) := Nat.land (Nat.shiftRight w off) mask
def idx (w : Nat) := Nat.land w 1048575
def tag (t center move near : Nat) := t ||| (move <<< 20) ||| (near <<< 40) ||| (center <<< 60)
def parentCut (g n w : Nat) := PackedCensus.cutWord g (field w 60 31) n (field w 20 1048575) (field w 40 1048575)
def clip (g : Nat) := CAP.slot 1024 g 0

theorem clip_graph (g : Nat) : laneGraph 24 (clip g)=laneGraph 24 g := by
  funext i j
  change (CAP.slot 1024 g 0).testBit (24*i.val+j.val) = _
  rw [cap_slot_bit (by have := i.isLt;have := j.isLt;omega)]
  simp [laneGraph]

def gather (base : Nat) (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => gather base f k + (f (base+k) <<< (1024*k))
theorem gather_eq (base len : Nat) (f : Nat → Nat) : gather base f len = Lanes.pack len (fun k => f (base+k)) := by
  induction len with
  | zero => simp [gather,CAP.packSum]
  | succ k ih => rw [gather,ih]; simp only [CAP.packSum,Finset.sum_range_succ,Nat.shiftLeft_eq]

def job (jobs j : Nat) := CAP.slot 160 jobs j
def source (jobs g n j : Nat) := frcN (job jobs j) fun w => clip (parentCut g n w)
def target (jobs : Nat) (dst : Nat → Nat) (j : Nat) := clip (dst (idx (job jobs j)))
def code (jobs j : Nat) := Nat.shiftRight (job jobs j) 65

def groupCheck (dst : Nat → Nat) (g n jobs base len : Nat) :=
  frcN (gather base (source jobs g n) len) fun a =>
  frcN (gather base (target jobs dst) len) fun b =>
  frcN (gather base (code jobs) len) fun c => Nat.beq (Lanes.run len a c) b

def Matched (dst : Nat → Nat) (g n jobs j : Nat) :=
  Same (laneGraph 24 (dst (idx (job jobs j)))) (laneGraph 24 (parentCut g n (job jobs j)))

theorem group_sound {dst : Nat → Nat} {g n jobs base len : Nat} (ok : groupCheck dst g n jobs base len=true)
    (i : Nat) (hi : i<len) : Matched dst g n jobs (base+i) := by
  have a (j) : source jobs g n j < 2^1024 := CAP.slot_lt _ _ _
  have b (j) : target jobs dst j < 2^1024 := CAP.slot_lt _ _ _
  have c (j) : code jobs j < 2^1024 := by
    unfold code
    exact (Nat.shiftRight_le _ _).trans_lt ((CAP.slot_lt 160 jobs j).trans_le (by decide))
  unfold groupCheck at ok
  simp only [force_apply,Nat.beq_eq,gather_eq] at ok
  have yes := Lanes.route_sound (f:=fun k => source jobs g n (base+k)) (t:=fun k => target jobs dst (base+k))
    (c:=fun k => code jobs (base+k)) (fun j _ => a _) (fun j _ => b _) (fun j _ => c _) ok i hi
  simpa only [Matched,source,force_apply,target,clip_graph] using yes

def allGroups (f : Nat → Nat → Bool) (total : Nat) := allBelow (fun batch =>
  frcN (batch*16) fun start => f start (min 16 (total-start))) ((total+15)/16)
theorem group_at {f total} (ok : allGroups f total=true) {j : Nat} (hj : j<total) :
    f (j/16*16) (min 16 (total-j/16*16))=true := by
  unfold allGroups at ok
  have t := (allBelow_iff _ _).mp ok (j/16) (by omega)
  simpa only [force_apply] using t
def jobsOK (dst : Nat → Nat) (g n jobs total : Nat) := allGroups (groupCheck dst g n jobs) total
theorem all_jobs {dst : Nat → Nat} {g n jobs total : Nat} (h : jobsOK dst g n jobs total=true)
    {j : Nat} (hj : j<total) : Matched dst g n jobs j := by
  have t := group_at (f:=groupCheck dst g n jobs) (total:=total) h hj
  have yes := group_sound (dst:=dst) (g:=g) (n:=n) (jobs:=jobs) (base:=j/16*16)
    (len:=min 16 (total-j/16*16)) t (j%16) (by omega)
  rwa [show j/16*16+j%16=j by omega] at yes
end
end T20.PackedCensus.Batch
