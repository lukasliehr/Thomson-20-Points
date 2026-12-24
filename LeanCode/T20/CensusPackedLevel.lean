import T20.CensusPrefixSound
namespace T20.PackedCensus
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
open T20.Hull20.Census (Ring pos newEdge)
noncomputable section

structure RingData where
  degree : Nat
  forward : Nat
  inverse : Nat
  prefixes : Nat
  replies : Nat

def RingData.ring (D : RingData) : Ring := ⟨D.degree,⟨D.forward,D.inverse⟩,[]⟩
def tri (r s : Nat) := r*(r-1)/2+s
def cutOK (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :=
  let arc := arcWord D.prefixes s r i
  let hit := CAP.slot 128 D.replies (tri r s)
  frcN hit fun w =>
  frcN (w &&& 1048575) fun j =>
    Nat.blt j count && PackedCensus.testCut g (dst j) i n arc.1 arc.2 (n+1) (w >>> 20)
def allCuts (dst : Nat → Nat) (count g n i : Nat) (D : RingData) :=
  allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) || cutOK dst count g n i D s r) r) D.degree

def testRing (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :=
  Census.cycles q n (vertex i) D.ring && prefixesValid D.ring D.prefixes && allCuts dst count g n i D
def matrixLayout (g q : Nat) := Census.allPairs (fun r c => laneGraph 24 g r c == Census.edge q r c)
def testRow (dst : Nat → Nat) (count g q n : Nat) (rings : Nat → RingData) :=
  matrixLayout g q && allBelow (fun i => testRing dst count g q n i (rings i)) n

theorem arc_small {s r i : Nat} (p : Nat) (hi : i < 20) :
    (arcWord p s r i).1 < 2^20 ∧ (arcWord p s r i).2 < 2^20 := by
  simp only [arcWord]
  constructor
  · exact Nat.xor_lt_two_pow (CAP.slot_lt _ _ _) (CAP.slot_lt _ _ _)
  · exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow (CAP.slot_lt _ _ _) (CAP.slot_lt _ _ _))
      (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hi)

theorem covered {dst : Nat → Nat} {count g q n : Nat} {rings : Nat → RingData} {H : AdjTable}
    (hn : n < 20) (ok : testRow dst count g q n rings = true) (split : SplitOf (laneGraph 24 g) n H) :
    ∃ j < count, Same (laneGraph 24 (dst j)) H := by
  obtain ⟨hl,hrows⟩ := Bool.and_eq_true_iff.mp ok
  have eq : laneGraph 24 g = Census.edge q := funext fun a => funext fun b => eq_of_beq (Census.allPairs_sound hl a b)
  rw [eq] at split
  obtain ⟨i,u,v,C,hi,cut,rel⟩ := split
  let D := rings i.val
  have hr := (allBelow_iff _ _).mp hrows i.val hi
  have vi : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  obtain ⟨⟨cycle,hpref⟩,hcuts⟩ := (show (Census.cycles q n i D.ring = true ∧ prefixesValid D.ring D.prefixes = true) ∧
    allCuts dst count g n i.val D = true by simpa only [testRing,vi,Bool.and_eq_true] using hr)
  simp only [Census.cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at cycle
  obtain ⟨⟨⟨⟨hp,deg⟩,dn⟩,adj⟩,step⟩ := cycle
  let perm := D.ring.order.perm hp
  have link : Link (Census.edge q) i D.ring.d perm := by
    refine ⟨dn.trans hn,fun j => ?_,(allBelow_iff _ _).mp step⟩
    change Census.edge _ _ (D.ring.order.fn j) = true ↔ _
    rw [eq_of_beq (Census.allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,r,sr,rd,notEnd,iso⟩ := Census.convert_cut (R:=D.ring) link (fun _ => rfl) cut rel
  have h := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp hcuts r rd) s (by omega)
  have good : Census.legal D.ring s r = true := by simp [Census.legal,Nat.ble_eq,sr]; omega
  simp only [good,Bool.not_true,Bool.false_or,cutOK,CAP.frcN,Bool.and_eq_true,Nat.blt_eq] at h
  have arc := arc_exact hp (dn.trans hn).le hpref (by omega : s<r) rd i
  have bounds := arc_small (s:=s) (r:=r) D.prefixes i.isLt
  have f : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have hit := CensusAssociation.testCut_sound (fresh:=vertex n) bounds.1 bounds.2 eq
      (fun a => (arc a).1) (fun a => (arc a).2) (by rw [f,←testCut_eq]; exact h.2)
  rw [f] at hit
  obtain ⟨a,ea⟩ := hit
  obtain ⟨b,eb⟩ := iso
  exact ⟨_,h.1,a.trans b,fun x y => (ea x y).trans (eb _ _)⟩

end
end T20.PackedCensus
