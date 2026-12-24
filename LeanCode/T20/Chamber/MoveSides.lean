import T20.Chamber.MoveGrid
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

def side (g : Fin 2) (f : Fin 36) (a : A) := Faces.eid g (corner36 f a)

theorem corners : ∀ (g : Fin 2) (f : Fin 36) (a b : A), a ≠ b →
    let x := side g f a
    let z := side g f b
    (left g x = left g z ∧ right g x ≠ right g z) ∨
    (left g x = right g z ∧ right g x ≠ left g z) ∨
    (right g x = left g z ∧ left g x ≠ right g z) ∨
    (right g x = right g z ∧ left g x ≠ left g z) := by
  set_option maxHeartbeats 0 in
    decide +kernel

theorem adjacent_cap {g : Fin 2} {Y : Config} (hy : Eligible g Y) (f : Fin 36)
    {a b : A} (ne : a ≠ b) :
    product Y (left g (side g f a)) (right g (side g f a)) +
      product Y (left g (side g f b)) (right g (side g f b)) < 1.53 := by
  have e := corners g f a b ne
  generalize side g f a = x, side g f b = z at e ⊢
  have f1 := ((mask_ready g).2.1 x).1.ne
  have f2 := ((mask_ready g).2.1 z).1.ne
  have sw (i j : Label) : product Y i j = product Y j i := real_inner_comm ..
  rcases e with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · rw [p] at f1 ⊢
    exact pair_cap hy f1 f2 q
  · rw [sw (left g z),p]
    rw [p] at f1
    exact pair_cap hy f1 f2.symm q
  · rw [sw (left g x),p]
    rw [p] at f1
    exact pair_cap hy f1.symm f2 q
  · rw [sw (left g x),sw (left g z),p]
    rw [p] at f1
    exact pair_cap hy f1.symm f2.symm q

#print axioms adjacent_cap
end
end T20.Chamber.Move.Local
