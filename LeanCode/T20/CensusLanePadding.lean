import T20.CensusBatchRow
namespace T20.PackedCensus.Batch
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
set_option maxHeartbeats 40000
set_option exponentiation.threshold 4000

def salt (j : Nat) := ((j &&& 15) <<< 20) ||| (((j >>> 4) &&& 15) <<< 44)
def tagged (g j : Nat) := g ||| salt j
theorem salt_clear (j : Nat) (r c : Vertex) : (salt j).testBit (24*r.val+c.val)=false := by
  rcases r with ⟨r,hr⟩
  have z : (24*r+c.val<20 ∨ 24≤24*r+c.val) ∧ (24*r+c.val<44 ∨ 48≤24*r+c.val) := by
    have := c.isLt
    omega
  have lo (x k t : Nat) (h : t<k ∨ k+4≤t) : ((x &&& 15) <<< k).testBit t=false := by
    rw [Nat.testBit_shiftLeft]
    rcases h with h|h
    · rw [decide_eq_false (by omega : ¬k≤t),Bool.false_and]
    · have eq : (x &&& 15).testBit (t-k)=false :=
        Nat.testBit_lt_two_pow ((show x &&& 15<2^4 from Nat.and_le_right.trans_lt (by decide)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [eq,Bool.and_false]
  change (salt j).testBit (24*r+c.val)=false
  rw [salt,Nat.testBit_or,lo _ _ _ z.1,lo _ _ _ z.2,Bool.false_or]
theorem tagged_graph (g j : Nat) : laneGraph 24 (tagged g j)=laneGraph 24 g := by
  funext a b
  change (g ||| salt j).testBit (24*a.val+b.val)=_
  rw [Nat.testBit_or,salt_clear,Bool.or_false]
  rfl

def reverseGather (base : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (reverseGather base f k <<< 1024)+f (base+k)
theorem reverseGather_eq (base len : Nat) (f : Nat → Nat) : reverseGather base f len =
    Lanes.pack len (fun k => f (base+(len-1-k))) := by
  induction len with
  | zero => simp [reverseGather,CAP.packSum]
  | succ k ih =>
    rw [reverseGather,ih]
    change _ = CAP.packSum 1024 (k+1) _
    rw [CAP.packSum_succ,Nat.shiftLeft_eq]
    have e : Lanes.pack k (fun j => f (base+(k-1-j))) =
        Lanes.pack k (fun j => f (base+(k+1-1-(j+1)))) :=
      CAP.packSum_congr _ _ (fun j _ => congrArg f (by omega))
    rw [e]
    simp [Nat.mul_comm,Nat.add_comm]

def fastSource (jobs g n j : Nat) := frcN (job jobs j) fun w => clip (tagged (parentCut g n w) (idx w))
def fastTarget (jobs : Nat) (dst : Nat → Nat) (j : Nat) := frcN (idx (job jobs j)) fun k => clip (tagged (dst k) k)

def packedGroup (dst : Nat → Nat) (g n jobs base len : Nat) :=
    frcN (reverseGather base (fastSource jobs g n) len) fun x =>
    frcN (reverseGather base (fastTarget jobs dst) len) fun y =>
    frcN (reverseGather base (code jobs) len) fun c => Nat.beq (Lanes.run len x c) y

theorem packedGroup_sound {dst : Nat → Nat} {g n jobs base len : Nat} (ok : packedGroup dst g n jobs base len=true)
    (i : Nat) (hi : i<len) : Matched dst g n jobs (base+i) := by
  let ix := fun k => base+(len-1-k)
  have a (j) : fastSource jobs g n j < 2^1024 := CAP.slot_lt _ _ _
  have b (j) : fastTarget jobs dst j < 2^1024 := CAP.slot_lt _ _ _
  have c (j) : code jobs j < 2^1024 := (Nat.shiftRight_le _ _).trans_lt ((CAP.slot_lt 160 jobs j).trans_le (by decide))
  unfold packedGroup at ok
  simp only [force_apply,Nat.beq_eq,reverseGather_eq] at ok
  have yes := Lanes.route_sound (f:=fun k => fastSource jobs g n (ix k)) (t:=fun k => fastTarget jobs dst (ix k))
    (c:=fun k => code jobs (ix k)) (fun j _ => a _) (fun j _ => b _) (fun j _ => c _) ok (len-1-i) (by omega)
  rw [show ix (len-1-i)=base+i by dsimp [ix];omega] at yes
  simpa only [Matched,fastSource,fastTarget,force_apply,clip_graph,tagged_graph] using yes

def saltedJobs (dst : Nat → Nat) (g n jobs total : Nat) := allGroups (packedGroup dst g n jobs) total
theorem salted_all {dst : Nat → Nat} {g n jobs total : Nat} (h : saltedJobs dst g n jobs total=true) {j : Nat} (hj:j<total) :
    Matched dst g n jobs j := by
  have t := group_at (f:=packedGroup dst g n jobs) (total:=total) h hj
  have yes := packedGroup_sound (dst:=dst) (g:=g) (n:=n) (jobs:=jobs) (base:=j/16*16)
    (len:=min 16 (total-j/16*16)) t (j%16) (by omega)
  rwa [show j/16*16+j%16=j by omega] at yes
end
end T20.PackedCensus.Batch
