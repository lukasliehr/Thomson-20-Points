import T20.Chamber.MoveGrid
import T20.Rank.MaskFast
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Controls Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

open T20.Rank.Traverse (Tracking Legal work_bit level level_val halves floor_bounds refine_pos refine_lane start_at walk_hit Atlas walk visit visit_eq)
open FacePlan FaceTile Routing
def cuts (r : R) (f : Fin 36) : Cuts where
  low a := bytes (entryDomain r) (2*(Tile.pick r f a).val) 1
  high a := bytes (entryDomain r) (2*(Tile.pick r f a).val+1) 1


theorem fits {r : R} {f : Fin 36} {i : Index} (h : binSet r f i)
    (d : ℕ) (hd : d ≤ 4) :
    Legal (cuts r f) d (T20.Rank.Bulk.here (level d) i) (T20.Rank.Bulk.slot (level d) i) := by
  intro a
  let v := level d
  have b := floor_bounds v (i a)
  change T20.Rank.Tile.indices v i a * 2^(4-(level d).val) ≤ _ ∧ _ < (T20.Rank.Tile.indices v i a + 1)*2^(4-(level d).val) at b
  rw [level_val hd] at b
  have j : (cuts r f).low a ≤ (i a).val/2 ∧ (i a).val/2 < (cuts r f).high a := h.1 a
  change decide (2*(cuts r f).low a <
    (cubeIndex (T20.Rank.Bulk.here v i) (T20.Rank.Bulk.slot v i) a+1)*2^(4-d) ∧
    cubeIndex (T20.Rank.Bulk.here v i) (T20.Rank.Bulk.slot v i) a*2^(4-d)<2*(cuts r f).high a) = true
  rw [T20.Rank.Bulk.slot_index]
  exact decide_eq_true (by omega)

def track {r : R} {f : Fin 36} {i : Index} (h : binSet r f i) : Tracking (cuts r f) where
  pos d := T20.Rank.Bulk.here (level d) i
  cell d := T20.Rank.Bulk.slot (level d) i
  oct d := octOf (T20.Rank.Bulk.here (level (d+1)) i)
  next d hd := by
    unfold T20.Rank.Bulk.here
    rw [halves i 0 d hd,halves i 1 d hd,halves i 2 d hd]
    exact refine_pos .. 
  parent d hd := by
    unfold T20.Rank.Bulk.here T20.Rank.Bulk.slot
    rw [halves i 0 d hd,halves i 1 d hd,halves i 2 d hd]
    exact refine_lane .. 
  live := fits h


def pass (r : R) (f : Fin 36) (M : Atlas) := visit (cuts r f) M 4 0 ⟨0,0,0⟩ (2^512-1)

theorem hit {r : R} {f : Fin 36} {i : Index} {M : Atlas}
    (h : binSet r f i) (ok : pass r f M=true) :
    ∃ l : Scale,(M l.val (T20.Rank.Bulk.here l i)).ready.testBit (T20.Rank.Bulk.slot l i).val = true := by
  unfold pass at ok
  rw [visit_eq] at ok
  rw [←start_at i] at ok
  obtain ⟨d,_,hd,t⟩ := walk_hit (track h) M 4 0 _ rfl ok (by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Fin.isLt _))
  refine ⟨level d,?_⟩
  rw [level_val hd]
  exact t


#print axioms hit
end
end T20.Chamber.Move.Local
