import T20.LocalFormSum
import T20.EntryTransfer
import Mathlib.Logic.Equiv.Fin.Basic
namespace T20.LocalForm
open Finset T20.Numeric
noncomputable section
def ix (i : Site) (k : Axis) : Fin 60 := finProdFinEquiv (i,k)
def flat (d : Rows) (r : Fin 60) : ℝ :=
  let t := (finProdFinEquiv (m:=20) (n:=3)).symm r
  d t.1 t.2
@[simp] theorem flat_ix (d : Rows) (i : Site) (k : Axis) : flat d (ix i k)=d i k := by simp [flat,ix]
private theorem ix_div : ∀ i k, (ix i k).val/3=i.val := by decide +kernel
private theorem ix_mod : ∀ i k, (ix i k).val%3=k.val := by decide +kernel
private theorem sum60 (f : Fin 60 → ℝ) : (∑ r,f r)=∑ i : Site,∑ k : Axis,f (ix i k) :=
  ((finProdFinEquiv (m:=20) (n:=3)).sum_comp f).symm.trans (Fintype.sum_prod_type _)
private theorem radd (x y : Value) : (x.add y).real=x.real+y.real := rfl
private theorem rsub (x y : Value) : (x.sub y).real=x.real-y.real := rfl
private theorem rmul (x y : Value) : (x.mul y).real=x.real*y.real := rfl
private theorem r0 : (Value.nat 0).real=0 := Nat.cast_zero
private theorem r1000 : (Value.nat 1000).real=1000 := by norm_num [Value.nat]
private theorem r1474 : (Value.rat 1474 1000).real=1.474 := by change (1474:ℝ)/1000=_; norm_num
private theorem rhalf : (Value.rat 1 2).real=1/2 := by norm_num [Value.rat]

private theorem foldSkip (n a : ℕ) (f : ℕ → Value) (s : Value) :
    ((List.range n).foldl (fun u j => if j=a then u else u.add (f j)) s).real =
    s.real + ∑ j ∈ Finset.range n, if j=a then 0 else (f j).real := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : n=a
    · simpa only [if_pos h,add_zero] using ih
    · simp only [if_neg h,radd,ih,add_assoc]

variable (p : Fin 3 → Value) (X : Rows)
variable (hr : ∀ i : Site, ∀ k : Axis, (at3 (rows p i.val) k.val).real = X i k)
variable (hg : ∀ i j : Site, (gram (rows p i.val) (rows p j.val)).real = inner ℝ (X i) (X j))
variable (hc : ∀ i j : Site, i ≠ j → (charge p i.val j.val).real = ‖X i-X j‖⁻¹)

include hr hg hc in
private theorem single_real (i j : Site) (hij : i≠j) (k l : Axis) (s : Bool) :
    (singleBlock p i.val j.val k.val l.val s).real = single (X i) (X j) s k l := by
  cases s <;> by_cases e : k=l <;>
    simp [singleBlock,single,alpha,beta,Fin.val_inj,e,hg,hr,hc i j hij,radd,rsub,rmul,r0,r1474,rhalf] <;> ring <;> simp

include hr hg hc in
private theorem diag_fold (i : Site) (k l : Axis) :
    ((List.range 20).foldl (fun u j => if j=i.val then u else u.add (singleBlock p i.val j k.val l.val true)) (Value.nat 0)).real =
    ∑ j : Site,if j=i then 0 else single (X i) (X j) true k l := by
  rw [foldSkip,r0,zero_add]
  calc
    _ = ∑ j : Site, if j.val=i.val then 0 else (singleBlock p i.val j.val k.val l.val true).real :=
      (Fin.sum_univ_eq_sum_range (fun j => if j=i.val then 0 else (singleBlock p i.val j k.val l.val true).real) 20).symm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      by_cases e : j=i
      · simp [e]
      · simp only [Fin.val_inj,if_neg e]
        exact single_real p X hr hg hc i j (Ne.symm e) k l true

include hr hg hc in
theorem form_real (i j : Site) (k l : Axis) :
    (formEntry p (ix i k).val (ix j l).val).real = entry X i j k l := by
  by_cases e : i=j
  · subst j
    by_cases u : k=l <;> simp [formEntry,ix_div,ix_mod,entry,headBlock,rotEntry,Fin.val_inj,u,radd,rsub,rmul,r0,r1000,hg,hr,diag_fold p X hr hg hc]
  · by_cases u : k=l <;> simp [formEntry,ix_div,ix_mod,entry,headBlock,rotEntry,Fin.val_inj,e,u,radd,rsub,rmul,r0,r1000,hg,hr,single_real p X hr hg hc i j e]

include hr hg hc in
theorem symmetric_real (i j : Site) (k l : Axis) : symmetricForm p (ix i k) (ix j l) = entry X i j k l := by
  by_cases h : (ix i k).val ≤ (ix j l).val
  · simpa only [symmetricForm,min_eq_left h,max_eq_right h] using form_real p X hr hg hc i j k l
  · have h' := le_of_not_ge h
    simpa only [symmetricForm,min_eq_right h',max_eq_left h'] using (form_real p X hr hg hc j i l k).trans (entry_sym X j i l k)

include hr hg hc in
theorem formDecomposition (d : Rows) :
    (∑ a : Fin 60, ∑ b : Fin 60, flat d a*symmetricForm p a b*flat d b) =
      pairSum X d + 1000*(∑ i,(inner ℝ (X i) (d i))^2) + rotation X d := by
  rw [← localFormSum X d]
  simp only [sum60,flat_ix,symmetric_real p X hr hg hc,bil]
  exact sum_congr rfl fun i _ => sum_comm

theorem flatMass (d : Rows) : (∑ a : Fin 60,(flat d a)^2) = ∑ i,‖d i‖^2 := by
  rw [sum60]
  simp only [flat_ix,EuclideanSpace.real_norm_sq_eq]

include hr hg hc in
theorem certifiedForm (d : Rows) (g : ∀ k l : Axis, (∑ i,d i k*X i l)=∑ i,d i l*X i k) :
    (∑ a : Fin 60,∑ b : Fin 60, flat d a*symmetricForm p a b*flat d b) =
    pairSum X d + 1000*(∑ i,(inner ℝ (X i) (d i))^2) := by
  rw [formDecomposition p X hr hg hc,rotation_zero X d g,add_zero]
#print axioms certifiedForm
end
end T20.LocalForm
