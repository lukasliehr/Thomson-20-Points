import T20.CensusIncidence
import T20.CensusGapValue
import T20.CensusBatchJobs
import T20.CensusGapProfile
import T20.CensusBudgetCoverage
namespace T20.PackedCensus.Incidence
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
open T20.PackedCensus.Profile (missing missing_degrees SafeWord)
noncomputable section
def posWord (D : RingData) := D.replies >>> (32*(D.degree*(D.degree-1)/2))
def matchOne (count i jobs total : Nat) (D : RingData) (s r : Nat) :=
  frcN (CAP.slot 32 D.replies (tri r s)) fun w => frcN (w &&& 1048575) fun k =>
    Nat.blt k count && (let arc := arcWord D.prefixes s r i
                        Batch.matchTag jobs total (w >>> 20) k i arc.1 arc.2)
def checkedRing (count n g i old pat jobs total : Nat) (D : RingData) :=
  ringBasic g n i D && frcN (basis old D D.degree) fun B => frcN (posWord D) fun pos =>
    allBelow (fun s => test old B pos pat D s &&
      frcN (CAP.slot 20 pos s) fun row => Nat.beq row 0 ||
        allBelow (fun r => !(row.testBit r) || matchOne count i jobs total D s r) D.degree) D.degree

theorem no_loop (q : Nat) (k : Vertex) : Census.edge q k k=false := by
  have bad : Nat.blt k.val k.val=false := Bool.eq_false_iff.mpr (fun h => (Nat.lt_irrefl _) (Nat.blt_eq.mp h))
  simp [Census.edge,bad]

theorem degree_lt20 (q : Nat) (i : Vertex) : Census.degree (Census.edge q) i < 20 := by
  have sub : hood (Census.edge q) i ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => by subst j;simpa [no_loop] using hj,Finset.mem_univ _⟩
  exact (Finset.card_le_card sub).trans_lt (by simp)
theorem from_ring {dst : Nat → Nat} {count n g q : Nat} {i u v : Vertex} {C : Vertex → Bool} {H : AdjTable} {D : RingData}
    (hn : n<20) (hi : i.val<n) (eq : laneGraph 24 g=Census.edge q) (unused : col24 g n=0)
    {mask : Nat} (safe : SafeWord n (graphHist g) (CAP.slot 5 (degrees g 20) i.val) mask)
    {jobs total : Nat} (bundle : ∀ k<total, Batch.Matched dst g n jobs k)
    (ok : checkedRing count n g i.val (degrees g 20) mask jobs total D=true)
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
  simp only [force_apply] at cuts
  have h20 := rd.trans (dn.trans hn)
  have s20 : s<20 := by omega
  change r < D.degree at rd
  have row := (allBelow_iff _ _).mp cuts s (by omega)
  obtain ⟨hcheck,visited⟩ := Bool.and_eq_true_iff.mp row
  let pos := (CAP.slot 20 (posWord D) s)
  let old := degrees g 20
  have ix (t) (ht : t<20) : boundary old D t = Census.degree (Census.edge q) (p (vertex t)) :=
    Profile.degree_arg eq (Abstract.forward_index hp ht).symm
  let f := vertex n
  have fval : f.val=n := Nat.mod_eq_of_lt hn
  have iv : i≠f := fun h => by have e := congrArg Fin.val h;omega
  cases result : pos.testBit r with
  | true =>
    obtain zero|loop := Bool.or_eq_true_iff.mp visited
    · have e : pos=0 := Nat.eq_of_beq_eq_true zero
      rw [e,Nat.zero_testBit] at result;contradiction
    have h := (allBelow_iff _ _).mp loop r rd
    change (!pos.testBit r || matchOne count i.val jobs total D s r)=true at h
    simp only [result,Bool.not_true,Bool.false_or,matchOne,force_apply,Bool.and_eq_true,Nat.blt_eq] at h
    obtain ⟨bound,hit⟩ := h
    have arc := arc_exact hp (dn.trans hn).le pre (by omega : s<r) rd i
    have bounds := arc_small (s:=s) (r:=r) D.prefixes i.isLt
    have cutEq := CensusAssociation.cut_exact (fresh:=f) bounds.1 bounds.2 eq (fun z => (arc z).1) (fun z => (arc z).2)
    rw [fval] at cutEq
    exact ⟨_,bound,Net.same_trans (Batch.matchTag_sound bundle hit) (cutEq ▸ iso)⟩
  | false =>
    have xsmall := (ix s s20).trans_lt (degree_lt20 _ _)
    have ysmall := (ix r h20).trans_lt (degree_lt20 _ _)
    have bad := test_bit (pat:=mask) (old:=old) (pos:=posWord D) (D:=D) (dn.trans hn).le sr rd endpt result ysmall hcheck
    have impossible := safe (boundary old D s) (boundary old D r) (r-s-1) xsmall ysmall (by omega) bad
    have gone (k : Vertex) : Census.edge q k f=false := by
      have z := congrArg (fun w : Nat => w.testBit (24*k.val)) unused
      rw [←eq]
      simpa only [laneGraph,fval,col24_bit,Nat.zero_testBit] using z
    have yes := Abstract.gap_allowed (i:=i) (a:=p (vertex s)) (b:=p (vertex r)) (C:=C)
        fval iv (Census.edge_sym q) (no_loop q) gone p h20 act flags geo budget
    rw [ix s s20,ix r h20,Profile.degree_arg (k:=i) eq rfl,graphHist_eq,eq,yes] at impossible
    contradiction
end
end T20.PackedCensus.Incidence
