import T20.DihedralCells
namespace T20.Dihedral
open Interpolation AngleCells CertRange
noncomputable section
private theorem rotate_mean (X Y Z : Segment) (F : ℝ → ℝ → ℝ → ℝ) :
    FaceCell.mean (GridSupport.weight Y.t Z.t X.t) (vertexValues F Y Z X) =
    FaceCell.mean (GridSupport.weight X.t Y.t Z.t) (vertexValues (fun x y z => F y z x) X Y Z) := by
  rw [← nested_mean,← nested_mean]
  unfold Segment.avg GridSupport.lerp
  ring

theorem interpolate0 (n : Nat) {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good)
    {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
    (2^24:ℝ)*val n X.atT Y.atT Z.atT ≤ 2^24*FaceCell.mean (GridSupport.weight s t d) (vertexValues (val n) X Y Z) +
      (budget n u v w:ℝ) := by
  let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
  have last (x : ℝ) (hx : u.x.Holds x) (y : ℝ) (hy : v.x.Holds y) :
      Z.LowerCurvature (val n x y) (cost true (yr n u w v):ℝ) := by
    rw [show val n x y = (fun z => val n x z y) from funext (val_swap n x y)]
    exact (Dihedral.alongY n c b hd hx hy).pos
  have h := cube_upper X Y Z (val n) (fun _ hy _ hz => (Dihedral.alongX n a b c hs hy hz).pos)
    (fun _ hx _ hz => (Dihedral.alongY n b c ht hx hz).pos) last
  have eq : (budget n u v w:ℝ) = 2^24*(X.slack (cost true (xr n u v w)) +
      Y.slack (cost true (yr n u v w))+Z.slack (cost true (yr n u w v))) := by
    unfold budget X Y Z segFor Segment.slack
    push_cast; ring
  rw [eq]
  change 2^24*val n X.atT Y.atT Z.atT ≤ 2^24*FaceCell.mean (GridSupport.weight X.t Y.t Z.t) (vertexValues (val n) X Y Z) + _
  linarith only [h]

def rotatedVal (a : Fin 3) (n : Nat) (x y z : ℝ) := let q := rotated x y z a; val n q.1 q.2.1 q.2.2

theorem interpolate (ax : Fin 3) (n : Nat) {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good)
    {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
    let q := rotated u v w ax
    (2^24:ℝ)*rotatedVal ax n X.atT Y.atT Z.atT ≤
       2^24*FaceCell.mean (GridSupport.weight s t d) (vertexValues (rotatedVal ax n) X Y Z) + (budget n q.1 q.2.1 q.2.2:ℝ) := by
  let X := segFor u.x a.1 hs; let Y := segFor v.x b.1 ht; let Z := segFor w.x c.1 hd
  fin_cases ax
  · exact interpolate0 n a b c hs ht hd
  · have h := interpolate0 n b c a ht hd hs
    change _ ≤ 2^24*FaceCell.mean (GridSupport.weight Y.t Z.t X.t) (vertexValues (val n) Y Z X) + _ at h
    rw [rotate_mean X Y Z] at h
    exact h
  · have h := interpolate0 n c a b hd hs ht
    change _ ≤ 2^24*FaceCell.mean (GridSupport.weight Z.t X.t Y.t) (vertexValues (val n) Z X Y) + _ at h
    rw [rotate_mean Y Z X,rotate_mean X Y Z] at h
    exact h
#print axioms interpolate
end
end T20.Dihedral
