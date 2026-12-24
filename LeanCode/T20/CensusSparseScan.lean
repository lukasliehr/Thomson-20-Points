import T20.CensusSparseReceipt
import T20.CensusFillOrder
import T20.CensusTagSound
import T20.CensusThinBridge
namespace T20.PackedCensus.Sparse
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
private theorem allLegal : ∀ d s r : Vertex, s.val+2≤r.val → r.val<d.val → ¬(s.val=0 ∧ r.val+1=d.val) →
    (legal d.val).testBit (20*s.val+r.val)=true := by decide +kernel

theorem legal_at {d s r : Nat} (small : d<20) (sr : s+2≤r) (rd : r<d) (endpt : ¬(s=0 ∧ r+1=d)) :
    (legal d).testBit (20*s+r)=true := allLegal ⟨d,small⟩ ⟨s,by omega⟩ ⟨r,rd.trans small⟩ sr rd endpt

theorem scan_at {count jobs first i : Nat} {D : Thin.RingData} {s r len : Nat} (hr : r<20)
    (mark : (scan count jobs first i D len).testBit (20*s+r)=true) :
    ∃ k<len, let w := Thin.job jobs (first+k)
      endpointS w=s ∧ endpointR w=r ∧ accepted count i D w s r=true := by
  induction len with
  | zero => simp [scan] at mark
  | succ k ih =>
    rw [scan,force_apply,force_apply,force_apply] at mark
    split at mark
    · rename_i hit
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at mark
      rcases mark with prev|index
      · obtain ⟨j,hj,M⟩ := ih prev
        exact ⟨j,by omega,M⟩
      · let w := Thin.job jobs (first+k)
        have good := hit
        simp only [accepted,Bool.and_eq_true,Nat.blt_eq] at good
        have bound : endpointR w < 20 := good.1.1
        change 20*endpointS w+endpointR w=20*s+r at index
        have ss : endpointS w=s := by omega
        have rr : endpointR w=r := by omega
        refine ⟨k,by omega,ss,rr,?_⟩
        change accepted count i D w s r=true
        rw [←ss,←rr];exact hit
    · obtain ⟨j,hj,M⟩ := ih mark
      exact ⟨j,by omega,M⟩

theorem positive {dst : Nat → Nat} {g n count jobs total first len : Nat} {D : Thin.RingData} {i : Vertex} {s r : Nat}
    (hr:r<20) (endJobs : first+len ≤ total) (bundle : ∀ j<total, Batch.Matched dst g n jobs j)
    (mark : (scan count jobs first i.val D len).testBit (20*s+r)=true) :
    let arc := arcWord D.prefixes s r i.val
    ∃ t<count, Same (laneGraph 24 (dst t)) (laneGraph 24 (PackedCensus.cutWord g i.val n arc.1 arc.2)) := by
  obtain ⟨k,kl,_,_,ok⟩ := scan_at hr mark
  let w := Thin.job jobs (first+k)
  let arc := arcWord D.prefixes s r i.val
  obtain ⟨⟨_,bound⟩,eq⟩ := (show (r<20 ∧ Thin.idx w<count) ∧ (w &&& CAP.mask 65)=Fused.tagVal (Thin.idx w) i.val arc.1 arc.2 by
    simpa only [accepted,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] using ok)
  have lim := arc_small (s:=s) (r:=r) D.prefixes i.isLt
  have parts := Fused.tag_parts eq (Nat.and_le_right.trans_lt (by decide : 1048575<2^20)) (by have := i.isLt;omega) lim.1 lim.2
  have iso := bundle (first+k) (by omega)
  change Same (laneGraph 24 (dst (Thin.idx w))) (laneGraph 24 (Batch.parentCut g n w)) at iso
  exact ⟨_,bound,by simpa only [Batch.parentCut,parts.2.1,parts.2.2.1,parts.2.2.2] using iso⟩
end
end T20.PackedCensus.Sparse
