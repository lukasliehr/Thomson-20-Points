import T20.CensusSparseScan
import T20.CensusCachedRingSound
namespace T20.PackedCensus.Sparse
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
noncomputable section
set_option maxHeartbeats 60000

theorem geometry {dst : Nat → Nat} {count n g q jobs total : Nat} {i u v : Vertex} {B : Vertex → Bool} {H} {D : Thin.RingData} {pat : Nat → Nat}
    (hn : n<20) (hi : i.val<n) (eq : laneGraph 24 g=Census.edge q) (unused : col24 g n=0)
    (safe : ∀ d, Profile.SafeWord n (graphHist g) d (pat d))
    (bundle : ∀ j<total, Batch.Matched dst g n jobs j)
    (ok : ring pat count n g i.val (degrees g 20) jobs total D=true)
    (act : ActiveCut (Census.edge q) i u v B) (rel : ∀ c, Same (detached (Census.edge q) n i u v B c) H)
    (keep : Census.histAllowed (n+1) (Census.histogram H)=true) : ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  let old := degrees g 20
  let first := CAP.slot 16 D.replies 0
  let len := CAP.slot 16 D.replies 1
  let bits := scan count jobs first i.val D len
  obtain ⟨short,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨E,front,basic⟩ := PartialOrder.complete_order (D:=Thin.geometry D) (g:=g) (n:=n) (i:=i) hn short
  obtain ⟨cycle,pre⟩ := basic_ring hn eq basic
  simp only [Census.cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at cycle
  obtain ⟨⟨⟨⟨hp,low⟩,dn⟩,adj⟩,turn⟩ := cycle
  let p := E.ring.order.perm hp
  have link : Link (Census.edge q) i E.ring.d p := by
    refine ⟨dn.trans hn,fun k => ?_,(allBelow_iff _ _).mp turn⟩
    change Census.edge _ _ (E.ring.order.fn k)=true ↔ _
    rw [eq_of_beq (Census.allV_sound adj k),Nat.blt_eq]
  obtain ⟨s,r,col,sr,rd,endpt,cut,flags,geo,iso⟩ := Census.split_at_indices (R:=E.ring) link (fun _ => rfl) act rel
  have Edeg : E.degree = D.degree := front.deg
  have Dsmall : D.degree<20 := Edeg ▸ dn.trans hn
  have rd' : r<D.degree := rd.trans_eq Edeg
  have s20 : s<20 := by omega
  have r20 := rd.trans (dn.trans hn)
  change ¬(s=0 ∧ r+1=E.degree) at endpt
  have endD : ¬(s=0 ∧ r+1=D.degree) := by simpa only [←Edeg] using endpt
  simp only [force_apply,Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true,Nat.beq_eq] at checked
  obtain ⟨bound,choice⟩ := checked
  let f := vertex n
  have fval : f.val=n := Nat.mod_eq_of_lt hn
  have iv : i≠f := fun he => by have := congrArg Fin.val he;omega
  have ix (j) (hj : j<E.degree) :
      Incidence.boundary old (Thin.geometry D) j = Census.degree (Census.edge q) (p (vertex j)) := by
    have jD : j<D.degree := hj.trans_eq Edeg
    have v := (Abstract.forward_index hp (hj.trans (dn.trans hn))).trans (front.pos j jD)
    exact Profile.degree_arg eq v.symm
  cases hb : bits.testBit (20*s+r)
  · have tests : allBelow (Thin.test old (Thin.basis old D D.degree) bits (pat (CAP.slot 5 old i.val)) D) D.degree=true := by
      rcases choice with same|ts
      · change (bits &&& legal D.degree)=legal D.degree at same
        have m := congrArg (fun w : Nat => w.testBit (20*s+r)) same
        rw [Nat.testBit_and,hb,legal_at Dsmall sr rd' endD] at m
        contradiction
      · exact ts
    have raw := (allBelow_iff _ _).mp tests s (by omega)
    have known := Incidence.test_bit (old:=old) (D:=Thin.geometry D) (pos:=bits) (pat:=pat (CAP.slot 5 old i.val))
      Dsmall.le sr rd' endD (by rw [cap_slot_bit r20]; exact hb)
      ((ix r rd).trans_lt (Incidence.degree_lt20 _ _)) (by simpa only [Thin.test_eq,Thin.basis_eq,Thin.pos_eq,
        show (Thin.geometry D).degree=D.degree from rfl] using raw)
    have bad := safe _ _ _ _ ((ix s (by omega)).trans_lt (Incidence.degree_lt20 _ _))
      ((ix r rd).trans_lt (Incidence.degree_lt20 _ _)) (by omega) known
    have gone (j : Vertex) : Census.edge q j f=false := by
      have z := congrArg (fun w : Nat => w.testBit (24*j.val)) unused
      rw [←eq]
      simpa only [laneGraph,fval,col24_bit,Nat.zero_testBit] using z
    have yes := Abstract.gap_allowed (i:=i) (a:=p (vertex s)) (b:=p (vertex r)) (C:=B)
      fval iv (Census.edge_sym q) (Incidence.no_loop q) gone p r20 cut flags geo keep
    rw [ix s (by omega),ix r rd,Profile.degree_arg (k:=i) eq rfl,graphHist_eq,eq,yes] at bad
    contradiction
  · obtain ⟨t,b,isom⟩ := positive (s:=s) (r:=r) (D:=D) (i:=i) r20 bound bundle hb
    have arc := arc_exact hp (dn.trans hn).le pre (by omega : s<r) rd i
    have small := arc_small (s:=s) (r:=r) E.prefixes i.isLt
    have exactCut := CensusAssociation.cut_exact (fresh:=f) small.1 small.2 eq (fun z => (arc z).1) (fun z => (arc z).2)
    rw [fval,front.pre] at exactCut
    exact ⟨t,b,Net.same_trans isom (exactCut ▸ iso)⟩

end
end T20.PackedCensus.Sparse
