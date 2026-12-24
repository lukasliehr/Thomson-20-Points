import T20.DihedralPlanes
import T20.DihedralScalarSound
import T20.DihedralNodeCheck
namespace T20.Dihedral.Planes
open Scalar
noncomputable section
private theorem rank_eq {α} (z : ℤ) (k : ℤ → α) : rank z k=k z := by cases z <;> rfl
private theorem fixed_eq {α} (x : Scalar.Axis) (k : Scalar.Axis → α) : fixed x k=k x := by simp only [fixed,rank_eq]
private theorem cols_use (m b : Nat) (x y z : Scalar.Axis) (word : Nat) (ok : cols m b x y z word = true) (e : Fin 4) :
    check m (2*e.val+1) x y z (signed word (b+e.val)) = true := by
  simp only [cols,Bool.and_eq_true] at ok
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := ok
  fin_cases e <;> first | exact h0 | exact h1 | exact h2 | exact h3

def lossWord (m j k data : Nat) := chunk (chunk data j (19*(4*m))) k 19
def nodeWord (m j k data : Nat) := chunk (chunk data j (16*(4*m+1))) k 16

private theorem choose3 {α} (i j k : α) (p : α → α → α → Nat → Prop) (a : Fin 3)
    (h0 : p i j k 7) (h1 : p j k i 11) (h2 : p k i j 15) :
    let q := rotated i j k a; p q.1 q.2.1 q.2.2 (7+4*a.val) := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

private theorem cell_cut {m : Nat} {word : Nat} {x y z : Scalar.Axis} (active : 0 ≤ signed word 0)
    (ok : cell m word x y z = true) (e : Fin 4) (a : Fin 3) :
    let r := rotated x y z a
    check m (2*e.val+1) r.1 r.2.1 r.2.2 (signed word (7+4*a.val+e.val)) = true := by
  simp only [cell,if_neg (not_lt.mpr active),Bool.and_eq_true] at ok
  obtain ⟨⟨h0,h1⟩,h2⟩ := ok
  exact choose3 x y z (fun p q r b => check m (2*e.val+1) p q r (signed word (b+e.val)) = true) a
    (cols_use _ _ _ _ _ _ h0 e) (cols_use _ _ _ _ _ _ h1 e) (cols_use _ _ _ _ _ _ h2 e)

private theorem force_nat {α} (n : Nat) (k : Nat → α) : CAP.frcN n k = k n := rfl
private theorem plane_cell {m i data : Nat} (ok : plane m i data = true) (j k : Nat) (hj:j<4*m) (hk:k<4*m) :
    cell m (lossWord m j k data) (axis m i) (axis m j) (axis m k) = true := by
  simp only [plane,force_nat,fixed_eq] at ok
  exact (CAP.Enum.allBelow_iff _ _).mp ((CAP.Enum.allBelow_iff _ _).mp ok j hj) k hk

private theorem rmap {α β} (f : α → β) (i j k : α) (a : Fin 3) :
    rotated (f i) (f j) (f k) a = (f (rotated i j k a).1,f (rotated i j k a).2.1,f (rotated i j k a).2.2) := by fin_cases a <;> rfl

theorem plane_cut {m i data : Nat} (hm : 0 < m) (ok : plane m i data = true) (j k : Nat)
    (hj : j<4*m) (hk : k<4*m) (active : 0 ≤ signed (lossWord m j k data) 0) (a : Fin 3) (e : Fin 4) :
    let r := rotated i j k a
    allowance (2*e.val+1) (bin m r.1) (bin m r.2.1) (bin m r.2.2) ≤
      (signed (lossWord m j k data) (7+4*a.val+e.val):ℝ) := by
  have h := plane_cell ok j k hj hk
  have test := cell_cut active h e a
  let r := rotated i j k a
  dsimp only at test
  rw [rmap (axis m) i j k a] at test
  exact scalar_cut m hm r.1 r.2.1 r.2.2 e _ test

private theorem point_use (m i j k b word : Nat) (ok : pointCols m i j k b word=true) (e : Fin 4) :
    nodePass m i j k (2*e.val+1) (signed word (b+e.val)) = true := by
  simp only [pointCols,Bool.and_eq_true] at ok
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := ok
  fin_cases e <;> first | exact h0 | exact h1 | exact h2 | exact h3

theorem plane_node {m i data : Nat} (hm : 0 < m) (ok : nodes m i data = true) (j k : Nat)
    (hj : j<4*m+1) (hk : k<4*m+1) (a : Fin 3) (e : Fin 4) :
    2^24*rotatedVal a (2*e.val+1) (FaceBinning.qk m i) (FaceBinning.qk m j) (FaceBinning.qk m k) ≤
    (signed (nodeWord m j k data) (4+4*a.val+e.val):ℝ) := by
  simp only [nodes,CAP.frcN] at ok
  have h := (CAP.Enum.allBelow_iff _ _).mp ((CAP.Enum.allBelow_iff _ _).mp ok j hj) k hk
  change point m i j k (nodeWord m j k data) = true at h
  simp only [point,Bool.and_eq_true] at h
  obtain ⟨⟨h0,h1⟩,h2⟩ := h
  fin_cases a
  · exact nodePass_sound m i j k _ hm _ (point_use _ _ _ _ _ _ h0 e)
  · exact nodePass_sound m j k i _ hm _ (point_use _ _ _ _ _ _ h1 e)
  · exact nodePass_sound m k i j _ hm _ (point_use _ _ _ _ _ _ h2 e)
#print axioms plane_cut
#print axioms plane_node
end
end T20.Dihedral.Planes
