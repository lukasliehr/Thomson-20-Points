import T20.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace T20.LocalForm
noncomputable section
open Finset
abbrev Site := Fin 20
abbrev Axis := Fin 3
abbrev Rows := Site → V
abbrev Block := Axis → Axis → ℝ

def alpha (x y : V) : ℝ := 1.474*(‖x-y‖⁻¹)^5
def beta (x y : V) : ℝ := (‖x-y‖⁻¹)^3/2
def single (x y : V) (same : Bool) (k l : Axis) : ℝ :=
  alpha x y*y k*(if same then y l else x l) +
  (if k=l then (if same then -(inner ℝ x y*beta x y) else beta x y) else 0)
def headBlock (X : Rows) (i j : Site) (k l : Axis) : ℝ := if i=j then
  ∑ n, if n=i then 0 else single (X i) (X n) true k l
  else single (X i) (X j) false k l
def rotEntry (x y : V) (k l : Axis) : ℝ :=
  (if k=l then inner ℝ x y else 0)-x l*y k
def entry (X : Rows) (i j : Site) (k l : Axis) : ℝ :=
  headBlock X i j k l + (if i=j then 1000*X i k*X j l else 0) + rotEntry (X i) (X j) k l

theorem single_diag_sym (x y : V) (k l : Axis) : single x y true k l = single x y true l k := by
  by_cases e : k=l
  · subst l; rfl
  · simp only [single,if_true,if_neg e,if_neg (Ne.symm e),add_zero] <;> ring

theorem single_off_sym (x y : V) (k l : Axis) : single x y false k l = single y x false l k := by
  have a : alpha y x=alpha x y := by rw [alpha,alpha,norm_sub_rev y x]
  have b : beta y x=beta x y := by rw [beta,beta,norm_sub_rev y x]
  by_cases e : k=l
  · subst l; simp [single,a,b] <;> ring
  · simp [single,e,Ne.symm e,a,b] <;> ring

theorem entry_sym (X : Rows) (i j : Site) (k l : Axis) : entry X i j k l = entry X j i l k := by
  by_cases e : i=j
  · subst j
    have A : headBlock X i i k l=headBlock X i i l k := by
      simp only [headBlock,if_pos rfl]
      exact sum_congr rfl fun n _ => by by_cases h : n=i <;> simp [h,single_diag_sym (X i) (X n) k l]
    simp only [entry,if_pos rfl,A,rotEntry]
    by_cases h : k=l
    · subst l; rfl
    · simp [h,Ne.symm h] <;> ring
  · simp only [entry,headBlock,if_neg e,if_neg (Ne.symm e),add_zero,single_off_sym (X i) (X j) k l,rotEntry]
    by_cases h : k=l
    · subst l; simp [real_inner_comm (X i) (X j)] <;> ring
    · simp [h,Ne.symm h] <;> ring

def bil (u v : V) (A : Block) : ℝ := ∑ k, ∑ l, u k*A k l*v l
def diagPiece (x y u : V) : ℝ :=
  alpha x y*(inner ℝ y u)^2 - beta x y*inner ℝ x y*‖u‖^2
def offPiece (x y u v : V) : ℝ :=
  alpha x y*inner ℝ y u*inner ℝ x v + beta x y*inner ℝ u v

theorem bil_same (x y u : V) : bil u u (single x y true) = diagPiece x y u := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [bil,single,diagPiece,PiLp.inner_apply,Real.inner_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,h02,h12,Ne.symm h02,Ne.symm h12] <;> ring

theorem bil_diff (x y u v : V) : bil u v (single x y false) = offPiece x y u v := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [bil,single,offPiece,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three,h02,h12,Ne.symm h02,Ne.symm h12] <;> ring

def crossC (x : V) (r c : Axis) : ℝ :=
  match r.val,c.val with
  | 0,1 => -x 2 | 0,2 => x 1
  | 1,0 => x 2 | 1,2 => -x 0
  | 2,0 => -x 1 | 2,1 => x 0
  | _,_ => 0
def crossRow (x u : V) (r : Axis) := ∑ a, crossC x r a*u a

theorem bil_rot (x y u v : V) : bil u v (rotEntry x y) = ∑ r,crossRow x u r*crossRow y v r := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [bil,rotEntry,crossRow,crossC,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three,h02,h12,Ne.symm h02,Ne.symm h12] <;> ring
theorem bil_rad (x u : V) : bil u u (fun a b => 1000*x a*x b) = 1000*(inner ℝ x u)^2 := by
  norm_num [bil,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] <;> ring
theorem bil_add (u v : V) (A C : Block) : bil u v (fun a b => A a b + C a b) = bil u v A+bil u v C := by
  simp only [bil,mul_add,add_mul,sum_add_distrib]
theorem bil_sum (u v : V) (P : Site → Block) : bil u v (fun a b => ∑ i,P i a b) = ∑ i,bil u v (P i) := by
  simp only [bil,mul_sum,sum_mul]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end
end T20.LocalForm
