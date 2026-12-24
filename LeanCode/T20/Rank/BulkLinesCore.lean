import T20.Rank.BulkLayout
import T20.FaceAffineControl

namespace T20.Rank.Bulk
open CaseGeometry Tile Faces Routing
noncomputable section

def depthWords : Nat := fileSlice% "work/rank/tiles/levels.bin" 0 1169
def lineDepth (r : Tile.R) := bytes depthWords r.val 1
def usedWidth (r : Tile.R) : Nat := if lineDepth r = 4 then 248 else 120
def occurrence (r : Tile.R) (f : Fin 36) (a : Tile.A) :=
  2*(Tile.pick r f a).val + (Faces.sign (Tile.graph r) (corner36 f a)).val

namespace Block
abbrev Part := Fin 6
def bins (s : Part) : ℕ := ![8,16,32,64,64,64] s
def start (s : Part) : ℕ := ![0,8,24,56,120,184] s
def pickPart (l : Tile.Scale) (i : ℕ) : Part :=
  if i<64 then ⟨l.val, by omega⟩ else 5

def knotAt (s : Part) (j : ℕ) :=
  if s=5 then Tile.knot 4 (j+64) else Tile.knot (Fin.ofNat 5 s.val) j

def row (w : ℕ) (s : Part) := bytes w (16 * start s) (16 * bins s)

theorem length : ∀ s : Part, bins s ≤ 64 := by decide +kernel

theorem locations : ∀ (l : Tile.Scale) (i : Fin 128),
    let j := subindex l i
    j%64 < bins (pickPart l j) ∧ ((pickPart l j).val ≤ 3 ∨ l.val = 4) := by
  decide +kernel

theorem knots (l : Tile.Scale) (i : Fin 128) :
    let j := subindex l i
    knotAt (pickPart l j) (j%64) = Tile.knot l j := by
  have h : subindex l i < 128 := by
    fin_cases l <;> simp [Tile.subindex,Tile.stride] <;> omega
  dsimp only [pickPart]
  split
  · rename_i h0
    rw [Nat.mod_eq_of_lt h0]
    have ne : (⟨l.val,by omega⟩ : Part) ≠ 5 := fun e => (Nat.ne_of_lt l.isLt) (congrArg Fin.val e)
    rw [knotAt,if_neg ne]
    have q : Fin.ofNat 5 l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
    exact congrArg (fun v => Tile.knot v (subindex l i)) q
  · rename_i h0
    have hl := (locations l i).2
    simp only [pickPart, if_neg h0] at hl
    have last : l = 4 := Fin.ext (hl.resolve_left (by decide : ¬ (5:Part).val ≤ 3))
    rw [knotAt,if_pos rfl,show subindex l i%64+64=subindex l i by omega]
    rw [last]

end Block
end
end T20.Rank.Bulk
