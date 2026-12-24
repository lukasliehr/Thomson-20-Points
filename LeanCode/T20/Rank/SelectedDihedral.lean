import T20.Rank.FieldBounds
import T20.Rank.Inactive
import T20.Rank.CornerCells
import T20.Rank.TileGrid
namespace T20.Rank.Tile
open T20.Dihedral128 Dihedral
noncomputable section

structure Tables where
  nodes : Fin 129 → Fin 129 → ℕ
  nodeFlags : Fin 129 → Fin 129 → ℕ
  cells : Fin 128 → Fin 128 → ℕ
  cellFlags : Fin 128 → Fin 128 → ℕ

namespace Tables

def Valid (D : Tables) :=
  (∀ i j, checkedNodes i.val j.val 1 (D.nodes i j) (D.nodeFlags i j) = true) ∧
  (∀ i j, checkedCells i.val j.val 1 (D.cells i j) (D.cellFlags i j) = true)

def index (i : Index) (p : Fin 8) (a : A) := bumpNode (i a) (p.val.testBit a.val)

def node (D : Tables) (i : Index) (p : Fin 8) := trim (D.nodes (index i p 0) (index i p 1)) (32*(129*16))
def cell (D : Tables) (i : Index) := trim (D.cells (i 0) (i 1)) (32*(128*19))
def nodeUse (D : Tables) (i : Index) (p : Fin 8) :=
  mask16 (trim (D.nodeFlags (index i p 0) (index i p 1)) (16*129)) (index i p 2)
def cellUse (D : Tables) (i : Index) := mask16 (trim (D.cellFlags (i 0) (i 1)) (16*128)) (i 2)

def word (D : Tables) (i : Index) (p : Fin 8) (k : K) :=
  Planes.signed (D.node i p) ((index i p 2).val*16+4+k.val)
def loss (D : Tables) (i : Index) (k : K) :=
  Planes.signed (D.cell i) ((i 2).val*19+7+k.val)

def Selected (D : Tables) (i : Index) (k : K) :=
  (D.cellUse i).testBit k.val=true ∧ ∀ p : Fin 8, (D.nodeUse i p).testBit k.val=true

theorem offset (k : K) : 4*(axis k).val+(exponent k).val=k.val := by revert k;decide +kernel

theorem estimate {D : Tables} (ok : D.Valid) {i : Index} {k : K} (live : D.Selected i k)
    {u : A → ℝ} (h : ∀ a,u a ∈ Set.Icc (0:ℝ) 1) :
    2^24*rotatedVal (axis k) (2*(exponent k).val+1)
      (gridAt 32 (i 0) (u 0)) (gridAt 32 (i 1) (u 1)) (gridAt 32 (i 2) (u 2)) ≤
      FaceCell.mean (weights u) (fun p => (D.word i p k:ℝ)) + (D.loss i k:ℝ) := by
  have vertex (p : Fin 8) := nodeBound (index i p 0) (index i p 1) (index i p 2)
    (axis k) (exponent k) (D.node i p)
    (trim (D.nodeFlags (index i p 0) (index i p 1)) (16*129))
    (trim_lt ..) (trim_lt ..) (narrow_nodes (ok.1 _ _)) (by rw [offset];exact live.2 p)
  have claim := Dihedral128.physical (i 0) (i 1) (i 2) (axis k) (exponent k) (D.cell i)
    (trim (D.cellFlags (i 0) (i 1)) (16*128)) (trim_lt ..) (trim_lt ..)
    (narrow_cells (ok.2 _ _)) (by rw [offset];exact live.1)
    (fun p => D.word i p k) (by
      intro p
      have t := vertex p
      rw [add_assoc _ (4*(axis k).val) _,offset] at t
      exact t) (h 0) (h 1) (h 2)
  rw [add_assoc _ (4*(axis k).val) _,offset] at claim
  exact claim

#print axioms estimate
end Tables
end
end T20.Rank.Tile
