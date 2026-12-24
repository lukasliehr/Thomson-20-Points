import T20.CensusRowLayout
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
noncomputable section

def dig (p i : Nat) := 31 &&& (p >>> (5*i))
def leftCode (p : Census.Code) := allBelow (fun i => frcN (dig p.fwd i) fun k =>
  Nat.blt k 20 && Nat.beq (dig p.rev k) i) 20

theorem left_at {p : Census.Code} (h : leftCode p = true) (i : Vertex) :
    Census.digit p.fwd i < 20 ∧ Census.digit p.rev (p.fn i) = i.val := by
  have e := (allBelow_iff _ _).mp h i.val i.isLt
  simp only [force_apply,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at e
  refine ⟨e.1,?_⟩
  change dig p.rev ((dig p.fwd i.val)%20) = i.val
  rw [Nat.mod_eq_of_lt e.1]
  exact e.2

theorem left_valid {p : Census.Code} (h : leftCode p = true) : p.valid = true := by
  have left (i : Vertex) : Census.applyCode p.rev (p.fn i) = i :=
    Fin.ext ((congrArg (·%20) (left_at h i).2).trans (Nat.mod_eq_of_lt i.isLt))
  have onto := (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective left)).2
  unfold Census.Code.valid Census.allV
  apply (allBelow_iff _ _).mpr
  intro j hj
  let i := vertex j
  change ((Nat.blt (Census.digit p.fwd i) 20 && Nat.blt (Census.digit p.rev i) 20) &&
    ((Census.applyCode p.rev (p.fn i)==i) && (p.fn (Census.applyCode p.rev i)==i))) = true
  simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq]
  obtain ⟨a,ha⟩ := onto i
  have bound : Census.digit p.rev i < 20 := by rw [←ha,(left_at h a).2]; exact a.isLt
  exact ⟨⟨(left_at h i).1,bound⟩,left i,by rw [←ha,left]⟩

def prefixSteps (R : Census.Ring) (pref : Nat) := Nat.beq (CAP.slot 20 pref 0) 0 &&
  allBelow (fun j => Nat.beq (CAP.slot 20 pref (j+1)) (CAP.slot 20 pref j ||| (1 <<< digit R.order.fwd j))) R.d

theorem steps_prefix {R : Census.Ring} {pref : Nat} (h : prefixSteps R pref = true) :
    prefixesValid R pref = true := by
  obtain ⟨z,a⟩ := Bool.and_eq_true_iff.mp h
  apply (allBelow_iff _ _).mpr
  intro k hk
  apply Nat.beq_eq.mpr
  induction k with
  | zero => exact Nat.eq_of_beq_eq_true z
  | succ k ih =>
    have t := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp a k (by omega))
    rw [prefixBit,t,ih (by omega)]

def ringBasic (g n i : Nat) (D : RingData) :=
  leftCode D.ring.order && Nat.ble 4 D.degree && Nat.blt D.degree n &&
  prefixSteps D.ring D.prefixes && Nat.beq (rawRow g i) (CAP.slot 20 D.prefixes D.degree) &&
  allBelow (fun j => g.testBit (24 * dig D.forward j + dig D.forward ((j+1)%D.degree))) D.degree

theorem basic_ring {g q n : Nat} {i : Vertex} {D : RingData} (hn : n<20) (eq : laneGraph 24 g = Census.edge q)
    (ok : ringBasic g n i.val D=true) : Census.cycles q n i D.ring = true ∧ prefixesValid D.ring D.prefixes=true := by
  simp only [ringBasic,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨one,lb⟩,up⟩,steps⟩,rr⟩,cycle⟩ := ok
  have pf := steps_prefix steps
  have valid := left_valid one
  let p := D.ring.order.perm valid
  have localRow (z : Vertex) : laneGraph 24 g i z = Nat.blt (Census.pos D.ring z) D.degree := by
    rw [←row_bit,rr,prefix_at pf (by rfl : D.degree≤D.ring.d),prefix_pos D.ring valid (by omega : D.degree≤20)]
  have fwd (k : Nat) (h : k<20) : (D.ring.order.fn (vertex k)).val = dig D.forward k := by
    have e := (left_at one (vertex k)).1
    change (dig D.forward (k%20))%20=_
    change dig D.forward (k%20)<20 at e
    rw [Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt h]
  refine ⟨?_,pf⟩
  simp only [Census.cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
  refine ⟨⟨⟨⟨valid,lb⟩,up⟩,?_⟩,(allBelow_iff _ _).mpr (fun k hk => ?_)⟩
  · apply (allBelow_iff _ _).mpr
    intro j hj
    apply beq_iff_eq.mpr
    rw [←eq,localRow]
    exact congrArg (fun v : Vertex => Nat.blt v.val D.degree) (p.symm_apply_apply (vertex j))
  · change k < D.degree at hk
    have z := (allBelow_iff _ _).mp cycle k hk
    rw [←eq]
    change g.testBit (24*(D.ring.order.fn (vertex k)).val + (D.ring.order.fn (vertex ((k+1)%D.degree))).val) = true
    rw [fwd _ (by omega), fwd _ ((Nat.mod_lt _ (by omega)).trans (by omega))]
    exact z

end
end T20.PackedCensus
