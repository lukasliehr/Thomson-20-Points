import T20.AngleAxes
namespace T20.AngleCells
noncomputable section
open CertRange Interpolation AngleCurvature SphericalAngle

theorem physical_interpolation {u v w : R} {r : ℚ} (a : regular u) (b : regular v) (c : regular w)
    (h : detPass u v w r) {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (word : Fin 8 → ℤ) {lowerLoss upperLoss : ℤ}
    (lowerOK : budget false u v w r ≤ (lowerLoss:ℚ)) (upperOK : budget true u v w r ≤ (upperLoss:ℚ))
    (vertex : ∀ i, let θ := vertexValues angle (segFor u a.2.1 hs) (segFor v b.2.1 ht) (segFor w c.2.1 hd) i
      (word i:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ (word i:ℝ)+1) :
    let θ := angle (GridSupport.lerp s u.lo u.hi) (GridSupport.lerp t v.lo v.hi) (GridSupport.lerp d w.lo w.hi)
    let mean := FaceCell.mean (GridSupport.weight s t d) (fun i => (word i:ℝ))
    mean-(lowerLoss:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ mean+(upperLoss:ℝ) := by
  let X := segFor u a.2.1 hs
  let Y := segFor v b.2.1 ht
  let Z := segFor w c.2.1 hd
  let W := GridSupport.weight s t d
  let F := vertexValues angle X Y Z
  let θ := angle X.atT Y.atT Z.atT
  let r₁ := primaryBound u v w ⟨0,r⟩
  let r₂ := secondBound u v w ⟨0,r⟩
  let r₃ := secondBound u w v ⟨0,r⟩
  let slack (neg : Bool) := X.slack (cost neg r₁) + Y.slack (cost neg r₂) + Z.slack (cost neg r₃)
  have budget_eq (neg : Bool) : (budget neg u v w r:ℝ) = (2^24:ℝ)*slack neg+1 := by
    unfold budget slack Segment.slack X Y Z segFor
    push_cast
    dsimp only [r₁,r₂,r₃]
    ring
  have p : θ ≤ FaceCell.mean W F + slack true := cube_upper X Y Z angle
    (fun _ hy _ hz => (alongX a b c h hs hy hz).pos)
    (fun _ hx _ hz => (alongY a b c h ht hx hz).pos)
    (fun _ hx _ hy => (alongZ a b c h hd hx hy).pos)
  have n := cube_upper X Y Z (fun x y z => -angle x y z)
    (fun _ hy _ hz => (alongX a b c h hs hy hz).neg)
    (fun _ hx _ hz => (alongY a b c h ht hx hz).neg)
    (fun _ hx _ hy => (alongZ a b c h hd hx hy).neg)
  have ng : FaceCell.mean W (vertexValues (fun x y z => -angle x y z) X Y Z) = -FaceCell.mean W F := by
    unfold FaceCell.mean
    simp only [F,vertexValues,mul_neg,Finset.sum_neg_distrib]
  change -θ ≤ FaceCell.mean W (vertexValues (fun x y z => -angle x y z) X Y Z) + slack false at n
  rw [ng] at n
  let M := FaceCell.mean W (fun i => (word i:ℝ))
  have vl : M ≤ FaceCell.mean W (fun i => (2^24:ℝ)*F i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vertex i).1 (GridSupport.weight_nonneg hs ht hd i)
  have vu : FaceCell.mean W (fun i => (2^24:ℝ)*F i) ≤ FaceCell.mean W (fun i => (word i:ℝ)+1) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vertex i).2 (GridSupport.weight_nonneg hs ht hd i)
  have sc : FaceCell.mean W (fun i => (2^24:ℝ)*F i) = (2^24:ℝ)*FaceCell.mean W F := by
    unfold FaceCell.mean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have add : FaceCell.mean W (fun i => (word i:ℝ)+1) = M+1 := by
    simp only [M,FaceCell.mean,mul_add,mul_one,Finset.sum_add_distrib,show ∑ i,W i=1 from GridSupport.weight_sum s t d]
  rw [sc] at vu vl
  rw [add] at vu
  have lp := (Rat.cast_le (K:=ℝ)).mpr lowerOK
  have up := (Rat.cast_le (K:=ℝ)).mpr upperOK
  rw [budget_eq] at lp up
  push_cast at lp up
  change M-(lowerLoss:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ M+(upperLoss:ℝ)
  constructor <;> linarith only [p,n,vl,vu,lp,up]
#print axioms physical_interpolation
end
end T20.AngleCells
