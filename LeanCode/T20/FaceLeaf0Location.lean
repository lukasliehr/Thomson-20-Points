import T20.FaceLeaf0Complete
import T20.FaceTreeCoverage
namespace T20.FaceLeaf0
open FaceBinning CaseGeometry
noncomputable section
def edgeList : EdgeList mask where
  left := first
  right := lastV
  order e := by simpa only [(occurrences.2 _ _).1] using (geometric_incidence.2 (occ e 0)).1
  adjacent e := by
    have q := (geometric_incidence.2 (occ e 0)).2.2
    rw [(occurrences.2 e 0).1] at q
    exact q.2.2.2.1

def edgeOf (f : Facet) (a : Axis) := eId ⟨3*f.val+a.val, by omega⟩
def productAt (Y : Labels → V) (f : Facet) (a : Axis) :=
  product Y (first (edgeOf f a)) (lastV (edgeOf f a))
def binAt {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a : Axis) := assignment h edgeList (edgeOf f a)
def coarseBin (i : Fin 64) : Fin 8 := ⟨lower 0 i,(grids 0 i).1⟩
def bit16 (i : Fin 64) : Bool := decide (lower 1 i % 2 = 1)
private theorem children : ∀ i : Fin 64, (FacePilot16.child (coarseBin i) (bit16 i)).val = lower 1 i := by decide +kernel
def addressAt {Y : Labels → V} (h : Hull mask Y) (f : Facet) : Address :=
  let g := binAt h f
  ⟨coarseBin (g 0),coarseBin (g 1),coarseBin (g 2),bit16 (g 0),bit16 (g 1),bit16 (g 2)⟩
def levelOf (b : Cube) : Level := if b.fine then 1 else 0
def coordinate (b : Cube) (a : Axis) := if a=0 then b.x.val else if a=1 then b.y.val else b.z.val
def located {Y : Labels → V} (h : Hull mask Y) (f : Facet) := chooseCube f (addressAt h f)

theorem located_bin {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a : Axis) :
    coordinate (located h f) a = lower (levelOf (located h f)) (binAt h f a) := by
  let u := addressAt h f
  change coordinate (chooseCube f u) a = lower (levelOf (chooseCube f u)) (binAt h f a)
  by_cases hc : cellOK f false u.x u.y u.z = true
  · rw [show chooseCube f u = u.coarse from if_pos hc]
    fin_cases a <;> rfl
  · rw [show chooseCube f u = u.child from if_neg hc]
    fin_cases a <;> exact children _

theorem located_domain {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a : Axis) :
    belongs (levelOf (located h f)) (coordinate (located h f) a) (productAt Y f a) := by
  rw [located_bin]
  exact hull_cells h edgeList _ _

theorem located_lerp {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a : Axis) :
    let b := located h f
    let k := coordinate b a
    let m := sub (levelOf b)
    let t := productAt Y f a
    let u := fraction (levelOf b) k t
    u ∈ Set.Icc 0 1 ∧ GridSupport.lerp u (GridAngle.knot m k) (GridAngle.knot m (k+1)) = t := by
  dsimp only
  rw [located_bin]
  exact interpolate _ _ (edgeBand h edgeList _).1 (edgeBand h edgeList _).2

theorem located_weak {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a : Axis) :
    coordinate (located h f) a < sub (levelOf (located h f)) ↔ productAt Y f a < 0.425 := by
  rw [located_bin]
  exact weak_iff _ (edgeBand h edgeList _).1 (edgeBand h edgeList _).2 _
#print axioms located_lerp
end
end T20.FaceLeaf0
