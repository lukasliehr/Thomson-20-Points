import T20.Dihedral128.Sound
namespace T20.Dihedral128
open T20.Dihedral AngleCells Interpolation CertRange
noncomputable section
/-- A constructor for any one visited field on the 128-bin rank grid. Only the
selected cube and its eight directed vertex values enter the proof. -/
theorem physical (i j k : Fin 128) (a : Fin 3) (e : Fin 4) (data fm : Nat)
    (hd : data<2^(32*(128*19))) (hf : fm<2^(16*128)) (ok : checkedCells i j 1 data fm=true)
    (mark : (mask16 fm k).testBit (4*a.val+e.val)=true) (word : Fin 8 → ℤ)
    (vertex : ∀ p : Fin 8, 2^24*rotatedVal a (2*e.val+1) (FaceBinning.qk 32 (bumpNode i (p.val.testBit 0)))
      (FaceBinning.qk 32 (bumpNode j (p.val.testBit 1))) (FaceBinning.qk 32 (bumpNode k (p.val.testBit 2))) ≤ (word p:ℝ))
    {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hv : d ∈ Set.Icc (0:ℝ) 1) :
    2^24*rotatedVal a (2*e.val+1) (gridAt 32 i s) (gridAt 32 j t) (gridAt 32 k d) ≤
    FaceCell.mean (GridSupport.weight s t d) (fun p => (word p:ℝ)) + (Planes.signed data (k.val*19+7+4*a.val+e.val):ℝ) := by
  let X := segFor (band i).x (bandSpec i).1.1 hs
  let Y := segFor (band j).x (bandSpec j).1.1 ht
  let Z := segFor (band k).x (bandSpec k).1.1 hv
  let n := 2*e.val+1
  have lo (q) := (bandSpec q).2.2.1
  have hi (q) := (bandSpec q).2.2.2
  have vc (p : Fin 8) : 2^24*vertexValues (rotatedVal a n) X Y Z p ≤ (word p:ℝ) := by
    have pt (q : Fin 128) (v : Bool) : (if v then ((band q).x.hi:ℝ) else ((band q).x.lo:ℝ)) =
        (FaceBinning.qk 32 (bumpNode q v):ℝ) := by cases v <;> simp only [if_true,if_false,Bool.false_eq_true,bumpNode,hi,lo,Fin.val_castSucc,Fin.val_succ,↓reduceIte]
    change 2^24*rotatedVal a n (if p.val.testBit 0 then ((band i).x.hi:ℝ) else ((band i).x.lo:ℝ))
      (if p.val.testBit 1 then ((band j).x.hi:ℝ) else ((band j).x.lo:ℝ))
      (if p.val.testBit 2 then ((band k).x.hi:ℝ) else ((band k).x.lo:ℝ)) ≤ _
    rw [pt,pt,pt]; exact vertex p
  let u := rotated (band i) (band j) (band k) a
  have val : allowance n u.1 u.2.1 u.2.2 ≤ (Planes.signed data (k.val*19+7+4*a.val+e.val):ℝ) := by
    have c := cellBound i j k a e data fm hd hf ok mark
    fin_cases a <;> exact c
  have cut := tensor a n (bandSpec i).1 (bandSpec j).1 (bandSpec k).1 (bandSpec i).2.1 (bandSpec j).2.1 (bandSpec k).2.1 hs ht hv
  have atX (q : Fin 128) {s} (h : s∈Set.Icc (0:ℝ) 1) : (segFor (band q).x (bandSpec q).1.1 h).atT=gridAt 32 q s := by
    unfold Segment.atT segFor gridAt; simp only [lo,hi]
  change 2^24*rotatedVal a n X.atT Y.atT Z.atT ≤ 2^24*FaceCell.mean _ (vertexValues (rotatedVal a n) X Y Z)+_ at cut
  have result := cut.trans (add_le_add (show 2^24*FaceCell.mean (GridSupport.weight s t d) (vertexValues (rotatedVal a n) X Y Z)
      ≤ FaceCell.mean _ (fun p => (word p:ℝ)) by
      unfold FaceCell.mean; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (vc p) (GridSupport.weight_nonneg hs ht hv p)) val)
  dsimp only [X,Y,Z] at result
  rw [atX,atX,atX] at result
  exact result
#print axioms physical
end
end T20.Dihedral128
