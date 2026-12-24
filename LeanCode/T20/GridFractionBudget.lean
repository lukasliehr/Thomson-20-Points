import T20.GridFraction
import T20.AngleCuts8
namespace T20.GridFraction
open CertRange AngleCurvature AngleCells
namespace Q
def atom (n : ℤ) : Q := ⟨n,1,by decide⟩
def add (a b : Q) : Q := ⟨a.n*b.d+b.n*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩
def mul (a b : Q) : Q := ⟨a.n*b.n,a.d*b.d,Nat.mul_pos a.pos b.pos⟩
@[simp] theorem atom_val (n : ℤ) : (atom n).val=(n:ℚ) := by simp [atom,val]
@[simp] theorem add_val (a b : Q) : (a.add b).val=a.val+b.val := by
  have ha : (a.d:ℚ)≠0 := by exact_mod_cast a.pos.ne'
  have hb : (b.d:ℚ)≠0 := by exact_mod_cast b.pos.ne'
  simp [add,val]; field_simp <;> ring
@[simp] theorem mul_val (a b : Q) : (a.mul b).val=a.val*b.val := by
  simp [mul,val,div_mul_div_comm]
end Q

def span (a : I) : Q := ⟨(a.h-a.l)^2,a.d^2,pow_pos a.pos 2⟩
def part (neg : Bool) (a : I) : Q := ⟨max 0 (if neg then -a.l else a.h),a.d,a.pos⟩
def rr (r : Q) : I := ⟨0,r.n,r.d,r.pos⟩
def invYFast (a : I) : I :=
  let k := (a.d:ℤ)^2-a.h^2
  if hk : 0<k then ⟨0,(a.d:ℤ)^2,k.toNat,by omega⟩ else I.atom 0
@[simp] theorem rr_range (r : Q) : (rr r).range=⟨0,r.val⟩ := by simp [rr,I.range,Q.val]

theorem inv_range (a : I) (hq : a.h^2 < (a.d:ℤ)^2) : (invYFast a).range=invY a.range := by
  have hp : 0<(a.d:ℤ)^2-a.h^2 := sub_pos.mpr hq
  have ad : (a.d:ℚ)≠0 := by exact_mod_cast a.pos.ne'
  have small : (a.h:ℚ)^2<(a.d:ℚ)^2 := by exact_mod_cast hq
  have ne := (sub_pos.mpr small).ne'
  simp only [invYFast,invY,hp,↓reduceDIte,I.range,Int.cast_zero,zero_div]
  congr 1
  rw [←Int.cast_natCast (R:=ℚ), Int.toNat_of_nonneg hp.le]
  push_cast
  field_simp
  <;> ring

@[simp] theorem span_val (a : I) : (span a).val=(a.range.hi-a.range.lo)^2 := by
  simp [span,Q.val,I.range,←sub_div,div_pow]
@[simp] theorem part_val (neg : Bool) (a : I) : (part neg a).val=cost neg a.range := by
  have ha : (0:ℚ)≤a.d := by positivity
  cases neg <;> simp [part,Q.val,cost,I.range,←max_div_div_right ha,neg_div]

def primaryFast (u v w r : I) := ((v.mul w).sub u).mul (r.pow 3)
def secondFast (u v w r : I) :=
  let d := invYFast v
  let a := ((((I.atom 2).mul v).mul w).sub (u.mul ((I.atom 1).add (v.pow 2))))
  let b := (w.sub (u.mul v)).mul (v.sub (u.mul w))
  ((a.mul (d.pow 2)).mul r).add ((b.mul d).mul (r.pow 3))

theorem primary_range (u v w r : I) : (primaryFast u v w r).range = primaryBound u.range v.range w.range r.range := by
  simp only [primaryFast,primaryBound,I.mul_range,I.sub_range,I.pow_range]
theorem second_range (u v w r : I) (hv : v.h^2 < (v.d:ℤ)^2) :
    (secondFast u v w r).range = secondBound u.range v.range w.range r.range := by
  simp [secondFast,secondBound,inv_range v hv]
def budgetFast (neg : Bool) (u v w : I) (r : Q) : Q :=
  let a := (span u).mul (part neg (primaryFast u v w (rr r)))
  let b := (span v).mul (part neg (secondFast u v w (rr r)))
  let c := (span w).mul (part neg (secondFast u w v (rr r)))
  (((a.add b).add c).mul (Q.atom (2^21))).add (Q.atom 1)
theorem budget_val (neg : Bool) (u v w : I) (r : Q) (hv : v.h^2 < (v.d:ℤ)^2) (hw : w.h^2 < (w.d:ℤ)^2) :
    (budgetFast neg u v w r).val = budget neg u.range v.range w.range r.val := by
  simp [budgetFast,budget,primary_range,second_range _ _ _ _ hv,second_range _ _ _ _ hw]
  <;> ring
#print axioms budget_val
end T20.GridFraction
