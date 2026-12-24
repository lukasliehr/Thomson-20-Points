import T20.Gap.Quiet
namespace T20.Gap.Marked
open Finset
noncomputable section

theorem sine_zero {w : Witness} (hw : w ∈ witnesses) (m : Mode) (a : ℝ) :
    J (block w m) (basis (block w m) m a) (marker w (block w m) m 1) = 0 := by
  rw [←border_sum]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : m.val < w.force.length+1 ∧ i.val+m.val=w.force.length+1+1
  · have k := silent hw m
    have id : w.force.length+2-m.val = i.val := by omega
    unfold noSine at k
    simp only [id,i.isLt,hi.1,↓reduceDIte,↓reduceIte,Fin.eta] at k
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < (block w m).par.n - (if m.val=0 then 1 else 2)
    · have g := List.all_eq_true.mp k j (List.mem_finRange _)
      simp only [hj,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at g
      simp only [Block.matrix,Matrix.smul_apply,Matrix.map_apply,g.1,g.2,
        Int.cast_zero,smul_zero,add_zero,zero_mul]
    · simp only [basis,if_neg hj,mul_zero]
  · simp only [marker,if_neg hi,zero_mul]

theorem gain_re {w : Witness} (hw : w ∈ witnesses) (m : Mode) (t a c v : ℝ) :
    gain w m t a c v = (wave (c-t*a) (Bern.det t a c) m.val).1 *
      J (block w m) (basis (block w m) m a) (marker w (block w m) m 0) := by
  simp only [gain,sine_zero hw,mul_zero,add_zero]

#print axioms gain_re
end
end T20.Gap.Marked
