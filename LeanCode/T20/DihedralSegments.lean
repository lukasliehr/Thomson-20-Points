import T20.DihedralPlanes
namespace T20.Dihedral.Planes
open CAP
noncomputable section
def cellRow (m i j row : Nat) := frcN row fun data => fixed (Scalar.axis m i) fun x =>
  fixed (Scalar.axis m j) fun y => CAP.Enum.allBelow (fun k => fixed (Scalar.axis m k) fun z =>
    frcN (chunk data k 19) fun w => cell m w x y z) (4*m)
def nodeRow (m i j row : Nat) := frcN row fun data =>
  CAP.Enum.allBelow (fun k => frcN (chunk data k 16) fun w => point m i j k w) (4*m+1)
private theorem force_nat {α} (n) (f : Nat → α) : frcN n f=f n := rfl
private theorem force_int {α} (n) (f : ℤ → α) : rank n f=f n := by cases n <;> rfl
private theorem expose {α} (b) (f : Scalar.Axis → α) : fixed b f = f b := by simp only [fixed,force_int]
theorem from_cellRows (m i blob : Nat) (row : Fin (4*m) → Nat) (bind : ∀ j : Fin (4*m), row j = chunk blob j.val (19*(4*m)))
    (ok : ∀ j : Fin (4*m), cellRow m i j.val (row j)=true) : plane m i blob=true := by
  simp only [plane,force_nat,expose]; apply (CAP.Enum.allBelow_iff _ _).mpr
  intro j hj
  have check := ok ⟨j,hj⟩
  rw [bind] at check
  simpa only [cellRow,force_nat,expose] using check
theorem from_nodeRows (m i blob : Nat) (row : Fin (4*m+1) → Nat) (bind : ∀ j : Fin (4*m+1), row j = chunk blob j.val (16*(4*m+1)))
    (ok : ∀ j : Fin (4*m+1), nodeRow m i j.val (row j)=true) : nodes m i blob=true := by
  simp only [nodes,force_nat]; apply (CAP.Enum.allBelow_iff _ _).mpr
  intro j hj
  have check := ok ⟨j,hj⟩
  rw [bind] at check
  simpa only [nodeRow,force_nat] using check
end
end T20.Dihedral.Planes
