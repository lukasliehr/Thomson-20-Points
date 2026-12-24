import T20.DihedralCells
import T20.PairUnit
namespace T20.Dihedral
open CertRange
/-- Integer endpoints with a common positive denominator, avoiding gcd normalization
inside the independent finite sign checks. -/
structure Box where
  l : ℤ
  h : ℤ
  d : ℕ
  pos : 0<d
namespace Box
def read (b : Box) : R := ⟨b.l/(b.d:ℚ),b.h/(b.d:ℚ)⟩
def pt (n : ℤ) : Box := ⟨n,n,1,by decide⟩
def rat (q : ℚ) : Box := ⟨q.num,q.num,q.den,q.den_pos⟩
def sub (a b : Box) : Box :=
  ⟨a.l*b.d-b.h*a.d,a.h*b.d-b.l*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩
def add (a b : Box) : Box :=
  ⟨a.l*b.d+b.l*a.d,a.h*b.d+b.h*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h)),
   max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h)),a.d*b.d,Nat.mul_pos a.pos b.pos⟩

@[simp] theorem read_pt (n : ℤ) : (pt n).read = R.pt (n:ℚ) := by simp [pt,read,R.pt]
@[simp] theorem read_rat (q : ℚ) : (rat q).read = R.pt q := by simp [rat,read,R.pt,Rat.num_div_den]
@[simp] theorem read_sub (a b : Box) : (a.sub b).read = a.read.sub b.read := by
  have h1 : (a.d:ℚ)≠0 := by exact_mod_cast a.pos.ne'
  have h2 : (b.d:ℚ)≠0 := by exact_mod_cast b.pos.ne'
  unfold read sub R.sub; congr 1 <;> push_cast <;> field_simp <;> ring
@[simp] theorem read_add (a b : Box) : (a.add b).read = a.read.add b.read := by
  have h1 : (a.d:ℚ)≠0 := by exact_mod_cast a.pos.ne'
  have h2 : (b.d:ℚ)≠0 := by exact_mod_cast b.pos.ne'
  unfold read add R.add; congr 1 <;> push_cast <;> field_simp <;> ring
@[simp] theorem read_mul (a b : Box) : (a.mul b).read = a.read.mul b.read := by
  have d : 0<(a.d:ℚ)*b.d := by exact_mod_cast Nat.mul_pos a.pos b.pos
  unfold read mul R.mul; congr 1 <;> push_cast <;>
    simp only [min_div_div_right d.le,max_div_div_right d.le,div_mul_div_comm]
def pow (b : Box) : Nat → Box | 0 => pt 1 | n+1 => (b.pow n).mul b
@[simp] theorem read_pow (b : Box) (n) : (b.pow n).read = b.read.pow n := by
  induction n with | zero => simp [pow,R.pow] | succ n ih => simp [pow,R.pow,ih]

def cost (b : Box) : Box := ⟨max 0 (-b.l),max 0 (-b.l),b.d,b.pos⟩
@[simp] theorem cost_val (b : Box) : (cost b).read = R.pt (AngleCells.cost true b.read) := by
  have d : 0≤(b.d:ℚ) := by positivity
  simp [cost,read,R.pt,AngleCells.cost,← max_div_div_right d,neg_div]

def width (b : Box) : Box := ⟨b.h-b.l,b.h-b.l,b.d,b.pos⟩
@[simp] theorem width_val (b : Box) : b.width.read = R.pt (b.read.hi-b.read.lo) := by simp [width,read,R.pt,sub_div]
end Box
end T20.Dihedral
