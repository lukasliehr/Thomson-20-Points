import T20.CertRange
namespace T20.GridFraction
open CertRange
structure Q where
  n : ℤ
  d : ℕ
  pos : 0<d
def Q.val (a : Q) : ℚ := a.n/a.d
def Q.le (a b : Q) := a.n*(b.d:ℤ) ≤ b.n*(a.d:ℤ)
instance (a b : Q) : Decidable (a.le b) := inferInstanceAs (Decidable (_ ≤ _))
theorem Q.le_sound {a b : Q} : a.le b ↔ a.val ≤ b.val := by
  have ha : (0:ℚ)<a.d := by exact_mod_cast a.pos
  have hb : (0:ℚ)<b.d := by exact_mod_cast b.pos
  rw [Q.val,Q.val,div_le_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl (a:=a.le b)

structure I where
  l : ℤ
  h : ℤ
  d : ℕ
  pos : 0<d
namespace I
def range (a : I) : R := ⟨(a.l:ℚ)/a.d,(a.h:ℚ)/a.d⟩
def atom (n : ℤ) : I := ⟨n,n,1,by decide⟩
def add (a b : I) : I := ⟨a.l*b.d+b.l*a.d,a.h*b.d+b.h*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩
def sub (a b : I) : I := ⟨a.l*b.d-b.h*a.d,a.h*b.d-b.l*a.d,a.d*b.d,Nat.mul_pos a.pos b.pos⟩
def mul (a b : I) : I := ⟨min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h)),
  max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h)),a.d*b.d,Nat.mul_pos a.pos b.pos⟩
def pow (a : I) : ℕ → I
  | 0 => atom 1
  | j+1 => (a.pow j).mul a

@[simp] theorem atom_range (n : ℤ) : (atom n).range = R.pt (n:ℚ) := by simp [range,atom,R.pt]
@[simp] theorem add_range (a b : I) : (a.add b).range = a.range.add b.range := by
  have ha : (a.d:ℚ)≠0 := by exact_mod_cast a.pos.ne'
  have hb : (b.d:ℚ)≠0 := by exact_mod_cast b.pos.ne'
  unfold range add R.add
  congr 1 <;> push_cast <;> field_simp <;> ring
@[simp] theorem sub_range (a b : I) : (a.sub b).range = a.range.sub b.range := by
  have ha : (a.d:ℚ)≠0 := by exact_mod_cast a.pos.ne'
  have hb : (b.d:ℚ)≠0 := by exact_mod_cast b.pos.ne'
  unfold range sub R.sub
  congr 1 <;> push_cast <;> field_simp <;> ring
@[simp] theorem mul_range (a b : I) : (a.mul b).range = a.range.mul b.range := by
  have ha : (0:ℚ)<a.d := by exact_mod_cast a.pos
  have hb : (0:ℚ)<b.d := by exact_mod_cast b.pos
  have d := (mul_pos ha hb).le
  unfold range mul R.mul
  congr 1 <;> push_cast <;> simp only [min_div_div_right d,max_div_div_right d,div_mul_div_comm]
@[simp] theorem pow_range (a : I) (j : ℕ) : (a.pow j).range=a.range.pow j := by
  induction j with
  | zero => simp [pow,R.pow]
  | succ j h => simp [pow,R.pow,h]
end I
end T20.GridFraction
