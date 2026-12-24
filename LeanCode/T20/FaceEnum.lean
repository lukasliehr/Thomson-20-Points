import CAP.Enum.ListSound
import T20.FaceTileCached
namespace T20.FaceEnum
open T20.FaceTile Finset
noncomputable section
def all {n : Nat} [NeZero n] (p : Fin n → Bool) := CAP.Enum.allBelow (fun i => p (Fin.ofNat n i)) n
theorem all_spec {n : Nat} [NeZero n] (p : Fin n → Bool) : all p=true ↔ ∀ i,p i=true := by
  unfold all; rw [CAP.Enum.allBelow_iff]; constructor
  · intro h i
    simpa only [show Fin.ofNat n i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] using h i.val i.isLt
  · intro h i _; exact h _
theorem all_eq {n : Nat} [NeZero n] (p : Fin n → Bool) : all p = decide (∀ i,p i=true) :=
  Bool.eq_iff_iff.mpr ((all_spec p).trans decide_eq_true_iff.symm)
def sumNat (f : Nat → Int) (n : Nat) : Int := Nat.rec (motive := fun _ => Int) 0 (fun i s => f i + s) n
theorem sumNat_spec (f : Nat → Int) (n : Nat) : sumNat f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => change f n+sumNat f n=_; rw [ih,sum_range_succ,add_comm]
def sumF {n : Nat} [NeZero n] (f : Fin n → Int) := sumNat (fun i => f (Fin.ofNat n i)) n
theorem sumF_spec {n} [NeZero n] (f : Fin n → Int) : sumF f = ∑ i,f i := by
  rw [sumF,sumNat_spec,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))
def small (f : Face) :=
  decide (f.threshold.natAbs≤2^48) && all (fun a => decide ((f.mu a).natAbs≤2^26)) &&
    all (fun k => decide ((f.lam k).natAbs≤2^26)) && all (fun a => all (fun x =>
        (f.line a x false).natAbs≤2^45 && (f.line a x true).natAbs≤2^45))
theorem small_eq (f : Face) : small f = FaceTile.small f := by
  apply Bool.eq_iff_iff.mpr
  simp only [small,FaceTile.small,Bool.and_eq_true_iff,all_spec,decide_eq_true_eq,Int.abs_eq_natAbs]
  constructor
  · rintro ⟨⟨⟨ht,hm⟩,hl⟩,lines⟩
    refine ⟨by exact_mod_cast ht,fun a => by exact_mod_cast hm a,fun k => by exact_mod_cast hl k,fun a x b => ?_⟩
    cases b
    · exact_mod_cast (lines a x).1
    · exact_mod_cast (lines a x).2
  · rintro ⟨ht,hm,hl,ls⟩
    exact ⟨⟨⟨by exact_mod_cast ht,fun a => by exact_mod_cast hm a⟩,fun k => by exact_mod_cast hl k⟩,fun a x => ⟨by exact_mod_cast ls a x false,by exact_mod_cast ls a x true⟩⟩

def values {α} (f : Face) (p : Raw) (k : (Corner → Int) → α) :=
  freeze f.mu fun mu => freeze f.lam fun lam =>
  freeze (fun a => sumF (fun q => f.line a q false * p.indicator a q)) fun lows =>
  freeze (fun a => sumF (fun q => f.line a q true * p.indicator a q)) fun highs =>
  Pair.forceInt (f.threshold*unit) fun floor =>
  k (fun c => 16384*((if c.val.testBit 0 then highs 0 else lows 0)+(if c.val.testBit 1 then highs 1 else lows 1)+
      (if c.val.testBit 2 then highs 2 else lows 2)-floor) +
    sumF (fun a => mu a*(if 0<mu a then p.anglePos c a else p.angleNeg c a))+
    sumF (fun j => lam j*p.chord c j))
theorem values_eq {α} (f : Face) (p : Raw) (k : (Corner → Int) → α) : values f p k = k (base f p) := by
  simpa only [values,valuesCached,axisValue,sumF_spec] using valuesCached_eq f p k
def packedRun (f : Face) (p : Raw) (groups : List Group) :=
  small f && CAP.Enum.allList validGroup groups && values f p (fun b => all (fun c =>
    Pair.forceInt (b c) (fun z => CAP.Enum.allList (fun g => checkWord (groupWord g z (p.support c)) g.mask) groups)))
private theorem listEq {α} (f : α → Bool) (l : List α) : CAP.Enum.allList f l = l.all f :=
  Bool.eq_iff_iff.mpr ((CAP.Enum.allList_iff f l).trans List.all_eq_true.symm)
theorem packed_eq (f : Face) (p : Raw) (gs : List Group) : packedRun f p gs = run f p gs := by
  simp only [packedRun,run,small_eq,listEq,values_eq,all_eq]
end
end T20.FaceEnum
