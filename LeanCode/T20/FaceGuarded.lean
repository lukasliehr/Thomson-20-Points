import T20.FaceRootCap
namespace T20.FaceGuarded
open FaceTile Finset
noncomputable section
def product (a b : ℤ) := if a=0 then 0 else a*b
theorem product_eq (a b : ℤ) : product a b=a*b := by by_cases h : a=0 <;> simp [product,h]
def cosines (lam : Fin 12 → ℤ) (allZero : Bool) (p : Raw) (c : Corner) :=
  if allZero then 0 else FaceEnum.sumF (fun k => product (lam k) (p.chord c k))
def values {α} (f : Face) (p : Raw) (k : (Corner → ℤ) → α) :=
  freeze f.mu fun mu => freeze f.lam fun lam =>
  freeze (fun a => FaceEnum.sumF (fun q => f.line a q false*p.indicator a q)) fun lo =>
  freeze (fun a => FaceEnum.sumF (fun q => f.line a q true*p.indicator a q)) fun hi =>
  Pair.forceInt (f.threshold*unit) fun floor =>
  let withoutChord := FaceEnum.all (fun j => lam j==0)
  let go (empty : Bool) := k (fun c => 16384*((if c.val.testBit 0 then hi 0 else lo 0)+
      (if c.val.testBit 1 then hi 1 else lo 1)+(if c.val.testBit 2 then hi 2 else lo 2)-floor)+
    FaceEnum.sumF (fun a => product (mu a) (if 0<mu a then p.anglePos c a else p.angleNeg c a)) + cosines lam empty p c)
  if withoutChord then go true else go false

theorem values_eq {α} (f : Face) (p : Raw) (k : (Corner → ℤ) → α) : values f p k = k (base f p) := by
  rw [← FaceEnum.values_eq f p k]
  simp only [values,FaceEnum.values,freeze_eq,Pair.forceInt_eq,product_eq,cosines,if_true,if_false,Bool.false_eq_true]
  by_cases zero : FaceEnum.all (fun j => f.lam j==0)=true
  · have h (j : Fin 12) := beq_iff_eq.mp (((FaceEnum.all_spec _).mp zero) j)
    rw [if_pos zero]
    simp only [h,zero_mul,FaceEnum.sumF_spec,sum_const_zero,add_zero]
  · rw [if_neg zero]
def cost (g : Group) (z support : Int) :=
  if g.num=0 then if g.den=1 then 2^88*unit+z else 2^88*unit+(g.den:Int)*z
  else groupWord g z support
theorem cost_eq (g : Group) (z u : Int) : cost g z u=groupWord g z u := by
  unfold cost;split_ifs <;> simp_all [groupWord]
def fast (f : Face) (p : Raw) (gs : List Group) :=
  FaceEnum.small f && CAP.Enum.allList validGroup gs && values f p (fun b => FaceEnum.all (fun c =>
    Pair.forceInt (b c) (fun z => CAP.Enum.allList (fun g => checkWord (cost g z (p.support c)) g.mask) gs)))
theorem fast_eq (f : Face) (p : Raw) (gs : List Group) : fast f p gs = run f p gs := by
  rw [←FaceEnum.packed_eq];simp only [fast,FaceEnum.packedRun,cost_eq,values_eq,FaceEnum.values_eq]
def only (p : FaceRoot.BatchPage) (i : Nat) (f : Fin 36) :=
  CAP.frcN (FaceRoot.record p.data i f) fun gs => CAP.frcN (FaceRoot.profile p.data i f) fun v =>
    Pair.forceInt (FaceRoot.fee p.data i f) fun fee =>
      FaceRoot.packGroups (FaceRoot.parts gs) (fun groups => fast (FaceRoot.inputFace v fee) (decode bankN8X0Y0Z0 stripes) groups)
#print axioms fast_eq
end
end T20.FaceGuarded
