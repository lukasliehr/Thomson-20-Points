import T20.FaceQueuePriceSound
import T20.FaceLegBound
namespace T20.FaceQueue.Prices
open Finset
noncomputable section
private theorem correction_is_sum (u d p : Nat) :
    correction u d p = ∑ k : Fin 7,min 0 (W u d p k) := by
  simp [correction,W,Pair.correction,Pair.weights,Fin.sum_univ_succ]
  ring

theorem physical_radial (m u d w p : Nat) (s : Fin 12) (hs : Pair.slot m (Pair.firstLabel p) (Pair.secondLabel p)=s.val)
    (hn : s.val≠0) (ok : checkPair m u d w p=true) (t r : ℝ)
    (lo : ((Pair.Bern.productBand s).1:ℝ) ≤ t) (hi : t ≤ ((Pair.Bern.productBand s).2:ℝ))
    (nn : 0≤r) (ch : r^2=2-2*t) :
    (target w p:ℝ) ≤ ∑ k : Fin 7,(W u d p k:ℝ)*(2^26*(Pair.Bern.numerator k r/r)) := by
  obtain ⟨mass,h0,h1,avg⟩ := FaceNonedge.radial_rows s t r lo hi nn ch
  let charge (a : Fin 448) := (∑ k : Fin 7,(W u d p k:ℝ)*(FaceNonedge.entry s a k:ℝ)) +
      ∑ k : Fin 7,((min 0 (W u d p k):ℤ):ℝ)
  have all (a : Fin 448) : (target w p:ℝ) ≤ charge a := by
    have low := checked_row m u d w p s hs hn ok a
    rw [correction_is_sum] at low
    dsimp only [charge]; exact_mod_cast low
  exact (PairFloor.cellLower mass charge _ h0 h1 all).trans (avg (W u d p))

theorem nonedge_at {b : Routing.Block} {p : Page} {i : Nat} (pass : checkNonedges b p i=true)
    (k : Fin 190) (s : Fin 12) (t r : ℝ)
    (lo : ((Pair.Bern.productBand s).1:ℝ) ≤ t) (hi : t ≤ ((Pair.Bern.productBand s).2:ℝ)) (nn : 0≤r) (ch : r^2=2-2*t) :
    let g := Routing.bytes p.address (126*i) 4
    let off := Routing.bytes p.address (126*i+4) 4-b.faceStart
    let m := Routing.bytes b.masks (80*(g-b.first)) 80
    let d := Routing.bytes b.faceData (off+2) 1
    let u := Routing.bytes b.faceData (off+3) ((500*(d+2)+7)/8)
    let w := Routing.bytes p.book (1824*i) 1824
    Pair.slot m (Pair.firstLabel k) (Pair.secondLabel k)=s.val → s.val≠0 →
    (target w k:ℝ) ≤ ∑ l : Fin 7,(W u d k l:ℝ)*(2^26*(Pair.Bern.numerator l r/r)) := by
  dsimp only
  intro hs hn
  exact physical_radial _ _ _ _ _ s hs hn (checked_pair b p i pass k) t r lo hi nn ch
#print axioms nonedge_at
end
end T20.FaceQueue.Prices
