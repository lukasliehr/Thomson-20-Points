import T20.LocalFormBlocks
import T20.Stationary
namespace T20.LocalForm
noncomputable section
open Finset

def pairTerm (x y u v : V) : ℝ :=
  (‖x-y‖⁻¹)^3*(inner ℝ u v-inner ℝ x y*(‖u‖^2+‖v‖^2)/2) +
  1.474*(‖x-y‖⁻¹)^5*(inner ℝ y u+inner ℝ x v)^2
def pairSum (X d : Rows) := ∑ i,∑ j,if i < j then pairTerm (X i) (X j) (d i) (d j) else 0

private theorem two_pieces (x y u v : V) :
    (diagPiece x y u+offPiece x y u v)+(diagPiece y x v+offPiece y x v u) = pairTerm x y u v := by
  simp only [diagPiece,offPiece,pairTerm,alpha,beta,norm_sub_rev y x,real_inner_comm y x,real_inner_comm v u]
  ring
private theorem unordered (P : Site → Site → ℝ) (h : ∀ i, P i i=0) :
    (∑ i,∑ j,P i j) = ∑ i,∑ j,if i < j then P i j+P j i else 0 := by
  simpa only [h,sum_const_zero,zero_add] using T20.sum_diag_cross univ P

private theorem head_diag (X d : Rows) (i : Site) : bil (d i) (d i) (headBlock X i i) =
    ∑ n,if n=i then 0 else diagPiece (X i) (X n) (d i) := by
  unfold headBlock
  simp only [if_pos rfl,↓reduceIte]
  rw [bil_sum (d i) (d i) (fun n a b => if n=i then 0 else single (X i) (X n) true a b)]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n=i
  · simp [h,bil]
  · simp only [if_neg h,bil_same]

private theorem head_sum (X d : Rows) : (∑ i,∑ j,bil (d i) (d j) (headBlock X i j)) = pairSum X d := by
  let dg := fun i j => if j=i then 0 else diagPiece (X i) (X j) (d i)
  let ofd := fun i j => if j=i then 0 else offPiece (X i) (X j) (d i) (d j)
  have row (i : Site) : ∑ j,bil (d i) (d j) (headBlock X i j) = ∑ j,(dg i j+ofd i j) := by
    calc
      _ = ∑ j,((if j=i then ∑ n,dg i n else 0)+ofd i j) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases h : j=i
        · subst j; simpa only [if_pos rfl,ofd,add_zero,dg,↓reduceIte] using head_diag X d i
        · have hb : headBlock X i j = single (X i) (X j) false := by
            funext k l
            simp only [headBlock, if_neg (Ne.symm h)]
          simpa only [if_neg h,zero_add,ofd,hb] using bil_diff (X i) (X j) (d i) (d j)
      _ = _ := by simp [sum_add_distrib]
  calc
    _ = ∑ i,∑ j,(dg i j+ofd i j) := sum_congr rfl fun i _ => row i
    _ = ∑ i,∑ j,if i < j then (dg i j+ofd i j)+(dg j i+ofd j i) else 0 :=
      unordered _ (by intro i; simp [dg,ofd])
    _ = _ := by
      unfold pairSum
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp only [if_pos h,dg,ofd,if_neg h.ne,if_neg (Ne.symm h.ne),two_pieces]
      · simp only [if_neg h]

def rotation (X d : Rows) := ∑ r,(∑ i,crossRow (X i) (d i) r)^2
private theorem rotation_sq (X d : Rows) :
    (∑ i,∑ j,∑ r,crossRow (X i) (d i) r*crossRow (X j) (d j) r) = rotation X d := by
  calc
    _ = ∑ i,∑ r,∑ j,crossRow (X i) (d i) r*crossRow (X j) (d j) r := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r,∑ i,∑ j,crossRow (X i) (d i) r*crossRow (X j) (d j) r := sum_comm
    _ = _ := sum_congr rfl fun r _ => by rw [sq,Finset.sum_mul_sum]
theorem rotation_zero (X d : Rows)
    (gauge : ∀ k l : Axis, (∑ i,d i k*X i l) = ∑ i,d i l*X i k) : rotation X d = 0 := by
  have row (r : Axis) : (∑ i,crossRow (X i) (d i) r)=0 := by
    fin_cases r
    · change (∑ i,crossRow (X i) (d i) 0) = 0
      have h (i : Site) : crossRow (X i) (d i) 0 = d i 2*X i 1-d i 1*X i 2 := by norm_num [crossRow,crossC,Fin.sum_univ_three] <;> ring
      simp only [h,sum_sub_distrib, gauge 2 1, sub_self]
    · change (∑ i,crossRow (X i) (d i) 1) = 0
      have h (i : Site) : crossRow (X i) (d i) 1 = d i 0*X i 2-d i 2*X i 0 := by norm_num [crossRow,crossC,Fin.sum_univ_three] <;> ring
      simp only [h,sum_sub_distrib, gauge 0 2, sub_self]
    · change (∑ i,crossRow (X i) (d i) 2) = 0
      have h (i : Site) : crossRow (X i) (d i) 2 = d i 1*X i 0-d i 0*X i 1 := by norm_num [crossRow,crossC,Fin.sum_univ_three] <;> ring
      simp only [h,sum_sub_distrib, gauge 1 0, sub_self]
  simp [rotation,row]

theorem localFormSum (X d : Rows) : (∑ i,∑ j,bil (d i) (d j) (entry X i j)) =
    pairSum X d + 1000*(∑ i,(inner ℝ (X i) (d i))^2) + rotation X d := by
  have h (i j : Site) : bil (d i) (d j) (entry X i j) = bil (d i) (d j) (headBlock X i j) +
      (if j=i then 1000*(inner ℝ (X i) (d i))^2 else 0) + ∑ r,crossRow (X i) (d i) r*crossRow (X j) (d j) r := by
    unfold entry
    rw [bil_add, bil_add, bil_rot]
    by_cases e : j=i
    · subst j; simp only [if_pos rfl,↓reduceIte,bil_rad]
    · simp [e,Ne.symm e,bil]
  simp only [h,sum_add_distrib]
  simp only [head_sum,rotation_sq,Finset.sum_ite_eq',mem_univ,if_true,← mul_sum]
end
end T20.LocalForm
