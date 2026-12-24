import T20.Rank.TileScale
namespace T20.Rank.Tile
open CaseGeometry FaceBinning FaceQueue Routing
noncomputable section

abbrev Index := A → Fin 128
def binSet (r : R) (f : Fin 36) (i : Index) : Prop :=
  (∀ a, let k := 2*(pick r f a).val
        bytes (entryDomain r) k 1 ≤ (i a).val/2 ∧
          (i a).val/2 < bytes (entryDomain r) (k+1) 1) ∧
  ∀ a b, a ≠ b → ¬ ((i a).val/2<16 ∧ (i b).val/2<16)

def knotOf (l : Scale) (i : Index) (a : A) := knot l (subindex l (i a))
def point (s : A → Knot) (u : A → ℝ) (a : A) :=
  ((s a).left:ℝ) + (((s a).right:ℝ)-((s a).left:ℝ))*u a

def possible (p : A → ℝ) :=
  0 ≤ GridSupport.support (Support8.q:ℝ) (p 0) (p 1) (p 2)

/-- A table is needed only on its own box and only where the support
inequality holds. Negative support error is an empty-cell certificate. -/
def Estimates (s : A → Knot) (d : FaceCell.Data) := ∀ u : A → ℝ,
  (∀ a, u a ∈ Set.Icc (0:ℝ) 1) → possible (point s u) →
  let p := point s u
  let w := weights u
  0 ≤ d.supportErr ∧ 0 ≤ FaceCell.mean w (fun i => (d.support i:ℝ))+(d.supportErr:ℝ) ∧
  (∀ a, let b := (2:ℝ)^24*AngleCells.thetaAt (p 0) (p 1) (p 2) a
        let y := FaceCell.mean w (fun i => (d.theta i a:ℝ))
        y-(d.pos a:ℝ) ≤ b ∧ b ≤ y+(d.neg a:ℝ)) ∧
  ∀ k : K, (2:ℝ)^24*Dihedral.rotatedVal (axis k) (2*(exponent k).val+1) (p 0) (p 1) (p 2) ≤
    FaceCell.mean w (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ)

structure Receipt (r : R) (f : Fin 36) (s : A → Knot) (d : FaceCell.Data) : Prop where
  matched : Aligned r f d
  estimates : Estimates s d
  controls : 0 ≤ d.supportErr → ∀ a, Controls (s a) (coefficients r f a) (d.line a false) (d.line a true)
  corners : 0 ≤ d.supportErr → FaceCell.check d (marginWord r f)=true

/-- This cover no longer quantifies over point configurations or energy. -/
def Complete : Prop := ∀ r : R, ∀ f : Fin 36, ∀ i : Index, binSet r f i →
  ∃ l : Scale, ∃ d : FaceCell.Data, Receipt r f (knotOf l i) d

theorem supported {r : R} {Y : Config} (h : Hull (maskFor r) Y) (f : Fin 36) :
    possible (coord r Y f) := by
  have q := FaceGraph.supported (mesh_ok (graph r)) h f
  unfold possible coord physical
  norm_num [GridSupport.support,Support8.q,CaseGeometry.supportPoly] at q ⊢
  exact q

theorem assemble {r : R} {Y : Config} {f : Fin 36} {s : A → Knot} {d : FaceCell.Data}
    (recpt : Receipt r f s d) (h : Hull (maskFor r) Y)
    {u : A → ℝ} (parts : ∀ a, u a ∈ Set.Icc (0:ℝ) 1)
    (loc : ∀ a, prod r Y (pick r f a) = point s u a) : Cell r Y f d s u := by
  have eq : point s u = coord r Y f := funext fun a => ((coord_eq r Y f a).trans (loc a)).symm
  have ok := recpt.estimates u parts (eq.symm ▸ supported h f)
  dsimp only at ok
  rw [eq] at ok
  obtain ⟨active,supp,both,cos⟩ := ok
  refine ⟨recpt.matched,parts,loc,recpt.controls active,supp,?_,?_,?_,recpt.corners active⟩
  · intro a
    rw [←angle_eq]
    exact (both a).1
  · intro a
    rw [←angle_eq]
    exact (both a).2
  · intro k
    rw [←rotated]
    exact cos k

#print axioms assemble
end
end T20.Rank.Tile
