import T20.CensusGapValue
import T20.CensusBatchJobs
import T20.CensusGapProfile
import T20.CensusBudgetCoverage
namespace T20.PackedCensus.Batch
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
open T20.PackedCensus.Profile (missing missing_degrees SafeWord)
noncomputable section
def matchTag (jobs total j k i m a : Nat) := Nat.blt j total &&
  frcN (job jobs j) fun w => Nat.beq (idx w) k && Nat.beq (field w 60 31) i &&
    Nat.beq (field w 20 1048575) m && Nat.beq (field w 40 1048575) a

theorem matchTag_sound {dst : Nat → Nat} {g n jobs total j k i m a : Nat}
    (h : ∀ z<total, Matched dst g n jobs z) (ok : matchTag jobs total j k i m a=true) :
    Same (laneGraph 24 (dst k)) (laneGraph 24 (PackedCensus.cutWord g i n m a)) := by
  simp only [matchTag,force_apply,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨bound,⟨⟨⟨eq,center⟩,move⟩,near⟩⟩ := ok
  have r := h j bound
  simpa only [Matched,parentCut,eq,center,move,near] using r



def cut (width : Nat) (dst : Nat → Nat) (count g n i base old mask jobs total : Nat) (D : RingData) (s r : Nat) :=
  frcN (CAP.slot width D.replies (tri r s)) fun w => frcN (w &&& 1048575) fun k =>
    if Nat.blt k count then
      let arc := arcWord D.prefixes s r i
      matchTag jobs total (w >>> 20) k i arc.1 arc.2
    else missing n base old i D s r mask

def checkedRing (width : Nat) (dst : Nat → Nat) (count n g i base old mask jobs total : Nat) (D : RingData) :=
  ringBasic g n i D && allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) || cut width dst count g n i base old mask jobs total D s r) r) D.degree

theorem from_ring {dst : Nat → Nat} {count n g q : Nat} {i u v : Vertex} {C : Vertex → Bool} {H : AdjTable} {D : RingData}
    (hn : n<20) (hi : i.val<n) (eq : laneGraph 24 g=Census.edge q) (unused : col24 g n=0)
    {mask : Nat} (safe : SafeWord n (graphHist g) (CAP.slot 5 (degrees g 20) i.val) mask)
    {jobs total width : Nat} (bundle : ∀ k<total, Matched dst g n jobs k)
    (ok : checkedRing width dst count n g i.val (graphHist g) (degrees g 20) mask jobs total D=true)
    (active : ActiveCut (Census.edge q) i u v C) (represent : ∀ c, Same (detached (Census.edge q) n i u v C c) H)
    (budget : Census.histAllowed (n+1) (Census.histogram H)=true) : ∃ k<count, Same (laneGraph 24 (dst k)) H := by
  obtain ⟨bc,cuts⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cycle,pre⟩ := basic_ring hn eq bc
  simp only [Census.cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at cycle
  obtain ⟨⟨⟨⟨hp,lb⟩,dn⟩,adj⟩,turn⟩ := cycle
  let p := D.ring.order.perm hp
  have link : Link (Census.edge q) i D.ring.d p := by
    refine ⟨dn.trans hn,fun k => ?_,(allBelow_iff _ _).mp turn⟩
    change Census.edge _ _ (D.ring.order.fn k) = true ↔ _
    rw [eq_of_beq (Census.allV_sound adj k),Nat.blt_eq]
  obtain ⟨s,r,col,sr,rd,endpt,act,flags,geo,iso⟩ := Census.split_at_indices
    (R:=D.ring) link (fun _ => rfl) active represent
  have hit := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp cuts r rd) s (by omega)
  have legal : Census.legal D.ring s r = true := by simp [Census.legal,Nat.ble_eq,sr];omega
  simp only [legal,Bool.not_true,Bool.false_or,cut,force_apply] at hit
  let f := vertex n
  have fval : f.val=n := Nat.mod_eq_of_lt hn
  have iv : i≠f := fun h => by have e := congrArg Fin.val h; omega
  have h20 := rd.trans (dn.trans hn)
  split at hit
  · rename_i bound
    have arc := arc_exact hp (dn.trans hn).le pre (by omega : s<r) rd i
    have bounds := arc_small (s:=s) (r:=r) D.prefixes i.isLt
    have cutEq := CensusAssociation.cut_exact (fresh:=f) bounds.1 bounds.2 eq (fun z => (arc z).1) (fun z => (arc z).2)
    rw [fval] at cutEq
    exact ⟨_,Nat.blt_eq.mp bound,Net.same_trans (matchTag_sound bundle hit) (cutEq ▸ iso)⟩
  · have loop (k : Vertex) : Census.edge q k k=false := by
      have bad : Nat.blt k.val k.val=false := Bool.eq_false_iff.mpr (fun h => (Nat.lt_irrefl _) (Nat.blt_eq.mp h))
      simp [Census.edge,bad]
    have gone (k : Vertex) : Census.edge q k f=false := by
      have z := congrArg (fun w : Nat => w.testBit (24*k.val)) unused
      rw [←eq]
      simpa only [laneGraph,fval,col24_bit,Nat.zero_testBit] using z
    have yes := Abstract.gap_allowed (i:=i) (a:=p (vertex s)) (b:=p (vertex r)) (C:=C)
        fval iv (Census.edge_sym q) loop gone p h20 act flags geo budget
    rw [missing_degrees eq i safe hp (by omega) h20,yes] at hit
    contradiction
end
end T20.PackedCensus.Batch
