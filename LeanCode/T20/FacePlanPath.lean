import T20.FacePlanSupport
namespace T20.FacePlan
open FaceTile
noncomputable section
structure Path where
  pos : Nat → Position
  cell : Nat → Lane
  oct : Nat → Fin 8
  desc : ∀ d,pos (d+1)=nextPos (pos d) (oct d)
  lane : ∀ d,parentLane (oct d) (cell (d+1))=cell d
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
private theorem readAnd {a b j : Nat} (h : a &&& b=a) (bit : a.testBit j=true) : b.testBit j=true := by
  have e := congrArg (fun w : Nat => w.testBit j) h
  simpa only [Nat.testBit_and,bit,Bool.true_and] using e

theorem walk_sound (x : Input) (cuts : Cuts) (p : Path) (d fuel need : Nat)
    (pass : walk x cuts fuel d (p.pos d) need=true) (visited : need.testBit (p.cell d).val=true)
    (feasible : ∀ t, d≤t → t≤d+fuel → (allowed (x.valid t (p.pos t)) cuts (8 <<< t) (p.pos t)).testBit (p.cell t).val=true) :
    ∃ t,d≤t ∧ t≤d+fuel ∧ (x.tile t (p.pos t)).priceMask.testBit (p.cell t).val=true := by
  have nz : need≠0 := by intro e; simp [e] at visited
  induction fuel generalizing d need with
  | zero =>
    simp only [walk,if_neg nz,frcE,beq_iff_eq] at pass
    have active := feasible d le_rfl (by omega)
    exact ⟨d,le_rfl,by omega,readAnd pass (by simp only [Nat.testBit_and,visited,active,Bool.and_self])⟩
  | succ fuel ih =>
    simp only [walk,if_neg nz,frcE,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq] at pass
    set act := allowed (x.valid d (p.pos d)) cuts (8 <<< d) (p.pos d) &&& need with act_eq
    set splitMask := (x.tile d (p.pos d)).splitMask &&& act with split_eq
    change (act &&& ((x.tile d (p.pos d)).priceMask ||| splitMask)=act) ∧ _ at pass
    have ab : act.testBit (p.cell d).val=true := by
      rw [act_eq,Nat.testBit_and,visited,feasible d le_rfl (by omega)];rfl
    have split := readAnd pass.1 ab
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at split
    rcases split with done|deeper
    · exact ⟨d,le_rfl,by omega,done⟩
    · have children := pass.2.resolve_left (show splitMask≠0 by intro z; simp [z] at deeper)
      have nextCheck := (CAP.Enum.allBelow_iff _ _).mp children (p.oct d).val (p.oct d).isLt
      have oct : Fin.ofNat 8 (p.oct d).val=p.oct d := Fin.ext (Nat.mod_eq_of_lt (p.oct d).isLt)
      change walk x cuts fuel (d+1) (nextPos (p.pos d) (Fin.ofNat 8 (p.oct d).val)) (childMask splitMask (Fin.ofNat 8 (p.oct d).val))=true at nextCheck
      rw [oct,←p.desc] at nextCheck
      have head : (childMask splitMask (p.oct d)).testBit (p.cell (d+1)).val = true := by rw [childMask_bit,p.lane];exact deeper
      have nozero : childMask splitMask (p.oct d)≠0 := by intro z; simp [z] at head
      obtain ⟨t,lo,hi,found⟩ := ih (d+1) _ nextCheck head (fun t lo hi => feasible t (by omega) (by omega)) nozero
      exact ⟨t,by omega,by omega,found⟩
#print axioms walk_sound
end
end T20.FacePlan
