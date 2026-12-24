import T20.FaceTileRun
namespace T20.FaceTile
open Finset
noncomputable section
def freeze {α} : {n : Nat} → (Fin n → ℤ) → ((Fin n → ℤ) → α) → α
  | 0,v,k => k v
  | n+1,v,k => Pair.forceInt (v 0) fun z => freeze (n:=n) (fun i => v i.succ) (fun t => k (Fin.cons z t))
theorem freeze_eq {α} {n : Nat} (v : Fin n → ℤ) (k : (Fin n → ℤ) → α) : freeze v k=k v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [freeze,Pair.forceInt_eq,ih]
    congr 1; funext i; cases i using Fin.cases <;> rfl
def axisValue (f : Face) (p : Raw) (a : Axis) (b : Bool) := ∑ q : Bin,f.line a q b*p.indicator a q
def valuesCached {α} (f : Face) (p : Raw) (k : (Corner → Int) → α) :=
  freeze f.mu fun mu => freeze f.lam fun lam =>
  freeze (fun a => axisValue f p a false) fun lows => freeze (fun a => axisValue f p a true) fun highs =>
  Pair.forceInt (f.threshold*unit) fun floor =>
  k (fun c => 16384*((if c.val.testBit 0 then highs 0 else lows 0)+(if c.val.testBit 1 then highs 1 else lows 1)+
      (if c.val.testBit 2 then highs 2 else lows 2)-floor) +
    (∑ a,mu a*(if 0<mu a then p.anglePos c a else p.angleNeg c a))+∑ j,lam j*p.chord c j)
theorem valuesCached_eq {α} (f : Face) (p : Raw) (k : (Corner → Int) → α) : valuesCached f p k=k (base f p) := by
  simp only [valuesCached,freeze_eq,Pair.forceInt_eq]
  congr 1
  funext c
  have each (a : Axis) : (if c.val.testBit a.val then axisValue f p a true else axisValue f p a false) =
      axisValue f p a (c.val.testBit a.val) := by cases eq : c.val.testBit a.val <;> rfl
  have a0 := each 0; have a1 := each 1; have a2 := each 2
  change (if c.val.testBit 0 then _ else _) = axisValue f p 0 (c.val.testBit 0) at a0
  change (if c.val.testBit 1 then _ else _) = axisValue f p 1 (c.val.testBit 1) at a1
  change (if c.val.testBit 2 then _ else _) = axisValue f p 2 (c.val.testBit 2) at a2
  rw [a0,a1,a2]
  simp only [base,axisValue,Fin.sum_univ_three,show (0:Axis).val=0 from rfl,show (1:Axis).val=1 from rfl,show (2:Axis).val=2 from rfl]
def cachedRun (f : Face) (p : Raw) (groups : List Group) :=
  small f && groups.all validGroup && valuesCached f p (fun b => decide (∀ c : Corner,
    Pair.forceInt (b c) (fun z => groups.all fun g => checkWord (groupWord g z (p.support c)) g.mask) = true))
theorem cachedRun_eq (f : Face) (p : Raw) (groups : List Group) : cachedRun f p groups = run f p groups := by
  rw [cachedRun,valuesCached_eq]; rfl
#print axioms cachedRun_eq
end
end T20.FaceTile
