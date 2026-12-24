import T20.Chamber.MoveMesh
import T20.Rank.PhysicalPrices
namespace T20.Chamber.Move
open Finset Pair.Accounting
open T20.Rank (priceBlock testPrice price_physical g fee highIdx lowIdx realFactor unround)
noncomputable section
def recordOK (r : Id) := priceBlock (maskFor r) (matrixFor r) (pricesFor r) 0 190
private theorem forceN {α} (n : Nat) (k : Nat → α) : CAP.frcN n k=k n := rfl
private theorem test_from {m u p : Nat} (ok : priceBlock m u p 0 190=true) (h : Fin 190) :
    testPrice m u p h.val=true := by
  simp only [priceBlock,forceN,Nat.zero_add] at ok
  exact (CAP.Enum.allBelow_iff _ _).mp ok h.val h.isLt
theorem test_at {r : Id} (ok : recordOK r = true) (h : Fin 190) :
    testPrice (maskFor r) (matrixFor r) (pricesFor r) h=true :=
  test_from (m:=maskFor r) (u:=matrixFor r) (p:=pricesFor r) ok h

def inProposedBand (r : Id) (h : Fin 190) (t : ℝ) :=
  (((lowIdx (pricesFor r) h:ℝ)-4096)/4096 ≤ t ∧ t ≤ ((highIdx (pricesFor r) h:ℝ)-4096)/4096)

theorem nonedge_price (r : Id) (ok : recordOK r=true) (h : Fin 190) (Y : Config) (hy : admissible Y)
    (ne : (Pair.adj (maskFor r) (Pair.firstLabel h)).testBit (Pair.secondLabel h)=false)
    (inside : inProposedBand r h (Harmonic.dot3 (Y (FaceLeaf0.firstV h)) (Y (FaceLeaf0.secondV h)))) :
    let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
    (fee (pricesFor r) h:ℝ)/2^36 ≤ ‖Y i-Y j‖⁻¹-2*Harmonic.bandKernel Y rowRank (realFactor (matrixFor r)) i j := by
  intro i j
  let t := Harmonic.dot3 (Y i) (Y j)
  obtain ⟨a,b,ha,hb,all⟩ := price_physical (test_at ok h) ne Rank.Radial.column_entry
  have lo : Rank.Radial.point a≤t := by unfold Rank.Radial.point; rw [ha]; exact inside.1
  have hi : t≤Rank.Radial.point b := by unfold Rank.Radial.point; rw [hb]; exact inside.2
  have l := all t lo hi
  push_cast at l
  have c := unround Y hy (matrixFor r) i j
  change 2^26*Rank.Radial.price (g (matrixFor r) (Pair.firstLabel h) (Pair.secondLabel h)) t-12*2^26 ≤ _ at c
  linarith only [l,c]
#print axioms nonedge_price
end
end T20.Chamber.Move
