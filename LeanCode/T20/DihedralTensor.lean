import T20.DihedralPlaneSound
namespace T20.Dihedral
open Interpolation AngleCells CertRange
noncomputable section

private theorem yPositive {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good) (cap : u.x.hi ≤ 0.778) (n : Nat) :
    0 ≤ sideCost n u v w := by
  have hi : (u.x.lo:ℝ) ≤ 0.778 := by
    have h := (Rat.cast_le (K:=ℝ)).2 (a.1.trans cap)
    norm_num at h ⊢; exact h
  have z : 0 ≤ stepHi u := mul_nonneg (sub_nonneg.mpr hi) (by norm_num [step])
  have v0 : (0:ℝ)≤v.f.hi := by exact_mod_cast b.2.2.2.1
  have w0 : (0:ℝ)≤w.f.hi := by exact_mod_cast c.2.2.2.1
  unfold sideCost; exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg z n) (le_max_left _ _)) (pow_nonneg v0 _)) w0

private theorem interpAxis0 (n : Nat) {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good)
    (cap : u.x.hi ≤ 0.778) {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
    (2^24:ℝ)*val n X.atT Y.atT Z.atT ≤ 2^24*FaceCell.mean (GridSupport.weight s t d) (vertexValues (val n) X Y Z) +
      allowance n u v w := by
  let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
  have xc (y z : ℝ) (hy : v.x.Holds y) (hz : w.x.Holds z) : X.LowerCurvature (fun x => val n x y z) (crossCost n u v w) := by
    have v0 : (0:ℝ)≤v.f.hi := by exact_mod_cast b.2.2.2.1
    have w0 : (0:ℝ)≤w.f.hi := by exact_mod_cast c.2.2.2.1
    have nn : 0≤crossCost n u v w := mul_nonneg (mul_nonneg (le_max_left _ _) v0) w0
    exact ⟨nn,_,_,fun x _ => derivX n x y z,fun x _ => derivX2 n x y z,fun _ hx => cross_bound n cap b c hx hy hz⟩
  have yc {v w : Band} {d : ℝ} (b : v.Good) (c : w.Good) (hd : d ∈ Set.Icc (0:ℝ) 1) (x z : ℝ) (hx : u.x.Holds x) (hz : w.x.Holds z) :
      (segFor v.x b.1 hd).LowerCurvature (fun y => val n x y z) (sideCost n u v w) := by
    have lt (y : ℝ) (hy : v.x.Holds y) : y<1 := hy.2.trans_lt (by exact_mod_cast b.2.1)
    exact ⟨yPositive a b c cap n,_,_,fun y hy => derivY n x y z (lt y hy),
      fun y hy => derivY2 n x y z (lt y hy),fun y hy => side_bound n cap b c hx hy hz⟩
  have zc (x y : ℝ) (hx : u.x.Holds x) (hy : v.x.Holds y) : Z.LowerCurvature (val n x y) (sideCost n u w v) := by
    rw [show val n x y = (fun z => val n x z y) from funext (val_swap n x y)]
    exact yc c b hd _ _ hx hy
  have h := cube_upper X Y Z (val n) (fun y hy z hz => xc y z hy hz) (fun x hx z hz => yc b c ht x z hx hz)
    (fun x hx y hy => zc x y hx hy)
  have eq : allowance n u v w = 2^24*(X.slack (crossCost n u v w)+ Y.slack (sideCost n u v w)+Z.slack (sideCost n u w v)) := by
    unfold allowance X Y Z segFor Segment.slack; ring
  rw [eq]
  change 2^24*val n X.atT Y.atT Z.atT ≤ 2^24*FaceCell.mean (GridSupport.weight X.t Y.t Z.t) (vertexValues (val n) X Y Z) + _
  linarith only [h]

private theorem rotMean (X Y Z : Segment) (F : ℝ → ℝ → ℝ → ℝ) :
    FaceCell.mean (GridSupport.weight Y.t Z.t X.t) (vertexValues F Y Z X) =
    FaceCell.mean (GridSupport.weight X.t Y.t Z.t) (vertexValues (fun x y z => F y z x) X Y Z) := by
  rw [← nested_mean,← nested_mean]; unfold Segment.avg GridSupport.lerp; ring

theorem tensor (ax : Fin 3) (n : Nat) {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good)
    (cu : u.x.hi ≤ 0.778) (cv : v.x.hi ≤ 0.778) (cw : w.x.hi ≤ 0.778)
    {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
    let q := rotated u v w ax
    (2^24:ℝ)*rotatedVal ax n X.atT Y.atT Z.atT ≤
       2^24*FaceCell.mean (GridSupport.weight s t d) (vertexValues (rotatedVal ax n) X Y Z) + allowance n q.1 q.2.1 q.2.2 := by
  let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
  fin_cases ax
  · exact interpAxis0 n a b c cu hs ht hd
  · have h := interpAxis0 n b c a cv ht hd hs
    change _ ≤ 2^24*FaceCell.mean (GridSupport.weight Y.t Z.t X.t) (vertexValues (val n) Y Z X) + _ at h
    rw [rotMean X Y Z] at h
    exact h
  · have h := interpAxis0 n c a b cw hd hs ht
    change _ ≤ 2^24*FaceCell.mean (GridSupport.weight Z.t X.t Y.t) (vertexValues (val n) Z X Y) + _ at h
    rw [rotMean Y Z X,rotMean X Y Z] at h
    exact h
#print axioms tensor
end
end T20.Dihedral
