import T20.Rank.MaskStep
import T20.Rank.BulkLayout
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Routing

def cuts (r : R) (f : Fin 36) : Cuts where
  low a := bytes (entryDomain r) (2*(Tile.pick r f a).val) 1
  high a := bytes (entryDomain r) (2*(Tile.pick r f a).val+1) 1

def level (d : Nat) : Scale := Fin.ofNat 5 d

theorem level_val {d : ℕ} (h : d≤4) : (level d).val=d := Nat.mod_eq_of_lt (by omega)

theorem halves (i : Index) (a : A) (d : ℕ) (h : d<4) :
    indices (level d) i a = indices (level (d+1)) i a / 2 := by
  have rule : ∀ s : Fin 4, ∀ x : Fin 128,
      subindex (level s.val) x = subindex (level (s.val+1)) x / 2 := by decide +kernel
  exact rule ⟨d,h⟩ (i a)

theorem floor_bounds (v : Scale) (x : Fin 128) :
    subindex v x * 2^(4-v.val) ≤ x.val ∧ x.val < (subindex v x + 1)*2^(4-v.val) := by
  revert v x
  decide +kernel

theorem fits {r : R} {f : Fin 36} {i : Index} (h : binSet r f i)
    (d : ℕ) (hd : d ≤ 4) :
    Legal (cuts r f) d (Bulk.here (level d) i) (Bulk.slot (level d) i) := by
  intro a
  let v := level d
  have b := floor_bounds v (i a)
  change indices v i a * 2^(4-(level d).val) ≤ _ ∧ _ < (indices v i a + 1)*2^(4-(level d).val) at b
  rw [level_val hd] at b
  have j : (cuts r f).low a ≤ (i a).val/2 ∧ (i a).val/2 < (cuts r f).high a := h.1 a
  change decide (2*(cuts r f).low a <
    (cubeIndex (Bulk.here v i) (Bulk.slot v i) a+1)*2^(4-d) ∧
    cubeIndex (Bulk.here v i) (Bulk.slot v i) a*2^(4-d)<2*(cuts r f).high a) = true
  rw [Bulk.slot_index]
  exact decide_eq_true (by omega)

def track {r : R} {f : Fin 36} {i : Index} (h : binSet r f i) : Tracking (cuts r f) where
  pos d := Bulk.here (level d) i
  cell d := Bulk.slot (level d) i
  oct d := octOf (Bulk.here (level (d+1)) i)
  next d hd := by
    unfold Bulk.here
    rw [halves i 0 d hd,halves i 1 d hd,halves i 2 d hd]
    exact refine_pos .. 
  parent d hd := by
    unfold Bulk.here Bulk.slot
    rw [halves i 0 d hd,halves i 1 d hd,halves i 2 d hd]
    exact refine_lane .. 
  live := fits h

theorem start_at (i : Index) : Bulk.here (level 0) i = ⟨0,0,0⟩ := by
  have each (a : A) : indices (level 0) i a/8=0 := by
    change (i a).val / 16 / 8 = 0
    omega
  simp only [Bulk.here,position,each]

def pass (r : R) (f : Fin 36) (M : Atlas) := walk (cuts r f) M 4 0 ⟨0,0,0⟩ (2^512-1)

theorem hit {r : R} {f : Fin 36} {i : Index} {M : Atlas}
    (h : binSet r f i) (ok : pass r f M=true) :
    ∃ l : Scale,(M l.val (Bulk.here l i)).ready.testBit (Bulk.slot l i).val = true := by
  unfold pass at ok
  rw [←start_at i] at ok
  obtain ⟨d,_,hd,t⟩ := walk_hit (track h) M 4 0 _ rfl ok (by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Fin.isLt _))
  refine ⟨level d,?_⟩
  rw [level_val hd]
  exact t

#print axioms hit
end
end T20.Rank.Traverse
