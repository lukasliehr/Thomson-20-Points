import T20.CensusForecast
import T20.CensusLate
namespace T20.PackedCensus
open T20.Hull20 CAP CAP.Enum
noncomputable section

def localReject (n g m near base old p : Nat) (i v a b : Vertex) :=
  frcN (cutWord g i.val v.val m near) fun child =>
    (Nat.blt 0 p && Nat.blt (capDegree n) (fastPop (CAP.slot 24 child ((p-1)%20)))) ||
    (if guardForecast g m near i v a b then !Census.histAllowed n (forecast base old child i v a b)
     else !Census.histAllowed n (fastRows child 20))

theorem localReject_eq (n g m near p : Nat) (i v a b : Vertex) :
    localReject n g m near (graphHist g) (degrees g 20) p i v a b =
    reject n (cutWord g i.val v.val m near) p := by
  unfold localReject reject
  rw [force_apply]
  split
  · rename_i good
    rw [useForecast good,graphHist,fastRows_eq]
  · rfl

def selectiveCut (dst : Nat → Nat) (count g n i base old : Nat) (D : RingData) (s r : Nat) :=
  let arc := arcWord D.prefixes s r i
  frcN arc.1 fun moved => frcN arc.2 fun near =>
  frcN (CAP.slot 128 D.replies (tri r s)) fun w =>
  frcN (w &&& 1048575) fun j =>
    if Nat.blt j count then testCut g (dst j) i n moved near (n+1) (w >>> 20)
    else if Nat.blt i 20 && Nat.blt n 20 then
      localReject (n+1) g moved near base old (w >>> 20) (vertex i) (vertex n)
        (vertex (digit D.forward s)) (vertex (digit D.forward r))
    else frcN (cutWord g i n moved near) fun child => reject (n+1) child (w >>> 20)

theorem selectiveCut_eq (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :
    selectiveCut dst count g n i (graphHist g) (degrees g 20) D s r = lateCut dst count g n i D s r := by
  simp only [selectiveCut,lateCut,force_apply,localReject_eq]
  split
  · rfl
  · split
    · rename_i bound
      obtain ⟨hi,hn⟩ := Bool.and_eq_true_iff.mp bound
      simp only [vertex,Nat.mod_eq_of_lt (Nat.blt_eq.mp hi),Nat.mod_eq_of_lt (Nat.blt_eq.mp hn)]
    · rfl

def selectiveRing (dst : Nat → Nat) (count g q n i base old : Nat) (D : RingData) :=
  Census.cycles q n (vertex i) D.ring && prefixesValid D.ring D.prefixes &&
  allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) || selectiveCut dst count g n i base old D s r) r) D.degree

theorem selectiveRing_eq (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :
    selectiveRing dst count g q n i (graphHist g) (degrees g 20) D = lateRing dst count g q n i D := by
  simp only [selectiveRing,lateRing,selectiveCut_eq]

end
end T20.PackedCensus
