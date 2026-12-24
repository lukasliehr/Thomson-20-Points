import T20.Rank.TileAccounting
namespace T20.Rank.Tile
open Finset CaseGeometry Faces FaceBinning FaceQueue
noncomputable section

/-- Interpolation assertions on one physical 128-grid face. -/
structure Bounds (r : R) (Y : Config) (f : Fin 36) (d : FaceCell.Data)
    (w : FaceCell.Corner → ℝ) : Prop where
  aligned : Aligned r f d
  weights : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  support : 0 ≤ FaceCell.mean w (fun i => (d.support i:ℝ)) + (d.supportErr:ℝ)
  lo : ∀ a, FaceCell.mean w (fun i => (d.theta i a:ℝ))-(d.pos a:ℝ) ≤ theta r Y f a
  hi : ∀ a, theta r Y f a ≤ FaceCell.mean w (fun i => (d.theta i a:ℝ))+(d.neg a:ℝ)
  chord : ∀ k, chi r Y f k ≤ FaceCell.mean w (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ)
  lines : FaceCell.mean w (fun i => (FaceCell.lineAt d i:ℝ)) ≤ 2^36 * ∑ a,radial r Y f a

theorem from_cell {r : R} {Y : Config} {f : Fin 36} {d : FaceCell.Data}
    {w : FaceCell.Corner → ℝ} (h : Bounds r Y f d w)
    (test : FaceCell.check d (marginWord r f) = true) :
    (marginWord r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (dihedral r Y) f := by
  have pos (k) : 0 ≤ d.lam k := by rw [h.aligned.lam]; exact le_max_left ..
  have est := FaceCell.check_sound test w h.weights h.total h.support
    (theta r Y f) (chi r Y f) h.lo h.hi h.chord pos
  rw [account h.aligned]
  linarith only [est,h.lines]

def Receipts : Prop :=
  ∀ r : R, ∀ Y : Config, admissible Y → stationary Y → ∀ h : Hull (maskFor r) Y,
    Fits (assignment h (edges (graphId (fileFor r)))) (entryDomain r) →
    lowEnergy Y → ∀ f : Fin 36, ∃ d w, Bounds r Y f d w ∧ FaceCell.check d (marginWord r f)=true

theorem local_of_receipts (h : Receipts) : LocalPrices := by
  intro r Y ha hs hull fit hu
  refine ⟨transfer r Y,dihedral r Y,dihedral_nonnegative r ha hs hu,?_⟩
  intro f
  obtain ⟨d,w,bounds,check⟩ := h r Y ha hs hull fit hu f
  exact from_cell bounds check

#print axioms local_of_receipts
end
end T20.Rank.Tile
