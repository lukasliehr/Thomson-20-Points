import T20.Chamber.MoveJoin
import T20.Rank.DomainGeometry
import T20.HullForcedSides
import T20.TerminalDomain
namespace T20.Chamber.Move.Bands
open T20.Rank (lowIdx highIdx)
open Finset CaseGeometry FaceBinning FaceQueue Routing
open scoped RealInnerProductSpace
noncomputable section
abbrev E := Fin 54
abbrev R := T20.Chamber.Move.Id
def graph (r : R) := graphId (fileFor r)
def size : ℕ := 16000000
def cutLo (d : ℕ) (e : E) := bytes d (2*e.val) 1
def cutHi (d : ℕ) (e : E) := min 64 (bytes d (2*e.val+1) 1)
def bottom (d : ℕ) (e : E) := max 4736800 (GridAngle.knotNum 16 (cutLo d e))
def top (d : ℕ) (e : E) := GridAngle.knotNum 16 (cutHi d e)
def low (d : ℕ) (e : E) : ℝ := (bottom d e:ℝ)/size
def high (d : ℕ) (e : E) : ℝ := (top d e:ℝ)/size

def Realization (r : R) (Y : Config) : Prop :=
  ∃ h : Hull (maskFor r) Y,Fits (assignment h (edges (graph r))) (entryDomain r)

theorem monotone_q {i j : ℕ} (h : i ≤ j) (k : j ≤ 64) : (qk 16 i:ℝ) ≤ (qk 16 j:ℝ) := by
  rcases eq_or_lt_of_le h with rfl|lt
  · rfl
  · exact (Rat.cast_le.mpr (fine_order ⟨i,by omega⟩ ⟨j,by omega⟩ lt).le)

theorem scale_knot (j : ℕ) : (qk 16 j:ℝ)=(GridAngle.knotNum 16 j:ℝ)/size := by
  norm_num [qk,size]

theorem edge_bound {r : R} {Y} (h : Realization r Y) (e : E) :
    low (entryDomain r) e ≤ product Y (left (graph r) e) (right (graph r) e) ∧
    product Y (left (graph r) e) (right (graph r) e) ≤ high (entryDomain r) e := by
  obtain ⟨H,fit⟩ := h
  let idx := assignment H (edges (graph r)) e
  let t := product Y (left (graph r) e) (right (graph r) e)
  have L := fit e
  have p : cutLo (entryDomain r) e ≤ idx.val := L.1
  have q : idx.val+1 ≤ cutHi (entryDomain r) e := le_min idx.isLt L.2
  have cell := hull_cells H (edges (graph r)) e 3
  have inside : (qk 16 idx.val:ℝ) ≤ t ∧ t  ≤  (qk 16 (idx.val+1):ℝ) := by
    have pos : lower 3 idx=idx.val := Nat.div_one _
    change (qk 16 (lower 3 idx):ℝ) ≤ t ∧ t ≤ (qk 16 (lower 3 idx+1):ℝ) ∧ _ at cell
    rw [pos] at cell;exact ⟨cell.1,cell.2.1⟩
  have a := (monotone_q p (by omega)).trans inside.1
  have b := inside.2.trans (monotone_q q (min_le_left ..))
  rw [scale_knot] at a b
  refine ⟨?_,b⟩
  have l : 5921/20000 ≤ t := (edgeBand H (edges (graph r)) e).1
  unfold low bottom
  rw [Nat.cast_max,←max_div_div_right (Nat.cast_nonneg size : (0:ℝ) ≤ size)]
  exact max_le ((by norm_num [size] : ((4736800:ℕ):ℝ)/size ≤ 5921/20000).trans l) a

def joins (g : Fin 2) (e : E) (x y : Label) :=
  (left g e=x ∧ right g e=y) ∨ (left g e=y ∧ right g e=x)
instance (g e x y) : Decidable (joins g e x y) := by unfold joins;infer_instance
theorem joins_edge {r Y e x y} (h : Realization r Y) (he : joins (graph r) e x y) :
    low (entryDomain r) e ≤ product Y x y ∧ product Y x y ≤ high (entryDomain r) e := by
  have b := edge_bound h e
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b
  · simpa only [product,real_inner_comm (Y (left (graph r) e)) (Y (right (graph r) e))] using b
#print axioms edge_bound
end
end T20.Chamber.Move.Bands
