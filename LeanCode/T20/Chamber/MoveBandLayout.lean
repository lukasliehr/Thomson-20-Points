import T20.Chamber.MoveBandEdges
import T20.RoutingInput
namespace T20.Chamber.Move.Bands
open T20.Rank (lowIdx highIdx)
open CaseGeometry Routing
open FaceLeaf0 (firstV secondV)
noncomputable section
abbrev H := Fin 190
def tags : Nat := fileSlice% "work/chamber/move/tags.bin" 0 3040
def entry (g : Fin 2) (h : H) := bytes tags (8*(190*g.val+h.val)) 8
def attr (s k : ℕ) := bytes s k 1
def mode (s : ℕ) := attr s 0
def a (s : ℕ) : Label := Fin.ofNat 20 (attr s 1)
def b (s : ℕ) : Label := Fin.ofNat 20 (attr s 2)
def edgeId (s k : ℕ) : E := Fin.ofNat 54 (attr s (k+3))
def commonOK (g : Fin 2) (h : H) (s : ℕ) :=
  let i := firstV h; let j := secondV h
  (1 ≤ mode s → joins g (edgeId s 0) i (a s) ∧ joins g (edgeId s 1) j (a s)) ∧
  (mode s=2 → a s ≠ b s ∧ joins g (edgeId s 2) i (b s) ∧ joins g (edgeId s 3) j (b s) ∧
      joins g (edgeId s 4) (a s) (b s) ∧ triangle (mask g) (a s) (b s) i ∧ triangle (mask g) (a s) (b s) j ∧
      ∀ k : Label, adjacent (mask g) k i=true → adjacent (mask g) k j=true → k=a s ∨ k=b s)
instance (g h s) : Decidable (commonOK g h s) := by unfold commonOK;dsimp only;infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem all_common : ∀ g : Fin 2,∀ h : H,commonOK g h (entry g h) := by decide +kernel

def band (g : Fin 2) (h : H) := Pair.Bern.productBand (Pair.slot (mask g) (firstV h) (secondV h))
def initialLow (g : Fin 2) (h : H) : ℤ := ⌊(band g h).1 *4096⌋
def initialHigh (g : Fin 2) (h : H) : ℤ := ⌈(band g h).2 *4096⌉

theorem baseline {g : Fin 2} {Y} (h : Hull (mask g) Y) (p : H) :
    (initialLow g p:ℝ)/4096  ≤  product Y (firstV p) (secondV p) ∧
    product Y (firstV p) (secondV p)  ≤  (initialHigh g p:ℝ)/4096 := by
  have le : firstV p < secondV p := (Pair.endpoint_full p).1
  have hd := h.pairs _ _ le
  change (↑(band g p).1:ℝ)  ≤  _ ∧ _  ≤  (↑(band g p).2:ℝ) at hd
  have lo := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le ((band g p).1*4096))
  have hi := (Rat.cast_le (K:=ℝ)).mpr (Int.le_ceil ((band g p).2*4096))
  unfold initialLow initialHigh
  push_cast at lo hi
  constructor <;> linarith only [lo,hi,hd.1,hd.2]
#print axioms all_common
#print axioms baseline
end
end T20.Chamber.Move.Bands
