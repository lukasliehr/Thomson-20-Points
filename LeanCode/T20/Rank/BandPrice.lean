import T20.Rank.BandLower
namespace T20.Rank.Bands
open CaseGeometry Finset
open FaceLeaf0 (firstV secondV)
open scoped RealInnerProductSpace
noncomputable section

def costOne (L z : ℕ) := 2*L*scale^2 ≤ 4096*z^2
def costTwo (L z : ℕ) := 4*889*L*scale^2 ≤ 4096*500*z^2
def costOpposite (d s L : ℕ) := 8*L*pWord d (edgeId s 4)*scale ≤ 4096*(pairedScore d s)^2
instance (L z) : Decidable (costOne L z) := by unfold costOne;infer_instance
instance (L z) : Decidable (costTwo L z) := by unfold costTwo;infer_instance
instance (d s L) : Decidable (costOpposite d s L) := by unfold costOpposite;infer_instance

def improved (d s L : ℕ) :=
  (1 ≤ mode s ∧ costOne L (commonA d s)) ∨
  (mode s=2 ∧ (costOne L (commonB d s) ∨ costTwo L (commonA d s+commonB d s) ∨ costOpposite d s L))
instance (d s L) : Decidable (improved d s L) := by unfold improved;infer_instance

def Lower (g : Fin 2) (p : H) (d paid : ℕ) :=
  (lowIdx paid p.val:ℤ) ≤ initialLow g p+4096 ∨ improved d (entry g p) (lowIdx paid p.val)
instance (g p d paid) : Decidable (Lower g p d paid) := by unfold Lower;infer_instance

theorem lower_price {r Y} (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 150.881568334)
    (pos : Realization r Y) (p : H) (pass : Lower (graph r) p (entryDomain r) (pricesFor r)) :
    bound (priceLow r p) ≤ product Y (firstV p) (secondV p) := by
  let i := firstV p; let j := secondV p
  let s := entry (graph r) p; let d := entryDomain r
  let x := a s; let y := b s
  have data : commonOK (graph r) p s := all_common _ _
  rcases pass with initial|update
  · have cmp : (priceLow r p:ℝ) ≤ (initialLow (graph r) p:ℝ)+4096 := by
      dsimp [priceLow]; exact_mod_cast initial
    have base := baseline (g:=graph r) pos.choose p
    unfold bound
    linarith only [cmp,base.1]
  have active : 1 ≤ mode s := by
    rcases update with a|a
    · exact a.1
    · change mode s=2 ∧ _ at a;omega
  have side {l : E} {i j : Label} (h : joins (graph r) l i j) :
      val (lowerWord d l) ≤ product Y i j := (lowerVal _ _).trans_le (joins_edge pos h).1
  have ix := side (data.1 active).1
  have jx := side (data.1 active).2
  have ca : val (commonA d s) ≤ product Y i x+product Y j x := by
    rw [commonA,val_add];exact add_le_add ix jx
  rcases update with ⟨_,test⟩|⟨mode2,other⟩
  · exact one_neighbor hy test ca
  obtain ⟨xy,ei,ej,mid,ti,tj,_⟩ := data.2 mode2
  have iy := side ei; have jy := side ej
  have cb : val (commonB d s) ≤ product Y i y+product Y j y := by
    rw [commonB,val_add];exact add_le_add iy jy
  rcases other with b1|b2|b3
  · exact one_neighbor hy b1 cb
  · have cap : product Y x y≤0.778 := (Separation.cap0778 hy hs hu x y xy).le
    apply two_neighbors hy b2 _ cap
    change val (commonA d s+commonB d s) ≤ _
    rw [val_add,inner_add_right,inner_add_left,inner_add_left]
    exact add_le_add ca cb
  · have uh := (joins_edge pos mid).2
    have fi := strong_sum hy pos.choose ti uh
    have fj := strong_sum hy pos.choose tj uh
    apply across hy b3 _ uh
    rw [pairedScore,val_add,val_max,val_max,val_add,val_add,inner_add_left,inner_add_right,inner_add_right]
    exact add_le_add (max_le fi (add_le_add ix iy)) (max_le fj (add_le_add jx jy))

def priceBounds (r : R) (p : H) : Prop :=
  isEdge (graph r) p=false → Lower (graph r) p (entryDomain r) (pricesFor r) ∧
    Upper (graph r) p (entryDomain r) (pricesFor r)

theorem all_bands {r Y} (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 150.881568334)
    (pos : Realization r Y) (two : Valence.twoMark.Valid Valence.two) (valid : ∀ p,priceBounds r p) :
    coversBands r Y := by
  intro p ne
  obtain ⟨low,high⟩ := valid p ne
  rw [Harmonic.dot3_inner]
  exact ⟨lower_price hy hs hu pos p low,upper_price hy hs hu two pos p ne high⟩
#print axioms all_bands
end
end T20.Rank.Bands
