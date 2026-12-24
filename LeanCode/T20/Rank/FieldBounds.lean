import T20.Dihedral128.Physical
namespace T20.Dihedral128
open T20.Dihedral T20.Dihedral.Planes
noncomputable section

def trim (w n : ℕ) := w % 2^n

theorem trim_lt (w n : ℕ) : trim w n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)

private theorem force {α} (x : ℕ) (k : ℕ → α) : CAP.frcN x k = k x := rfl

theorem slice (w n : ℕ) : chunk w 0 n = trim w (32*n) := by
  simp only [chunk,zero_mul,Nat.shiftRight_zero,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod,trim]

theorem idem (w n : ℕ) : trim (trim w n) n = trim w n := Nat.mod_mod _ _

private theorem rank_value {α} (z) (k : ℤ → α) : Planes.rank z k=k z := by cases z <;> rfl
private theorem fixed_value {α} (v : Scalar.Axis) (fn : Scalar.Axis → α) :
    Planes.fixed v fn=fn v := by simp only [Planes.fixed,rank_value]

private theorem one {p : ℕ → Bool} : CAP.Enum.allBelow p 1 = true ↔ p 0 = true :=
  ⟨fun h => (CAP.Enum.allBelow_iff _ _).mp h 0 (by decide),
    fun h => (CAP.Enum.allBelow_iff _ _).mpr fun n hn => (show 0=n by omega) ▸ h⟩

set_option exponentiation.threshold 2100 in
theorem narrow_nodes {i j data mask : ℕ} (h : checkedNodes i j 1 data mask = true) :
    checkedNodes i j 1 (trim data (32*(129*16))) (trim mask (16*129)) = true := by
  simp only [checkedNodes,force,one] at h ⊢
  have aux (v : Nat) : (v >>> (16*129*0)) &&& ((1 <<< (16*129))-1) = trim v (16*129) := by
    rw [Nat.mul_zero,Nat.shiftRight_zero,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod];rfl
  simp only [aux,slice,idem] at h ⊢
  exact h

theorem narrow_cells {i j data mask : ℕ} (h : checkedCells i j 1 data mask = true) :
    checkedCells i j 1 (trim data (32*(128*19))) (trim mask (16*128)) = true := by
  simp only [checkedCells,force,fixed_value,one] at h ⊢
  have aux (v : ℕ) : chunk v 0 64 = trim v (16*128) := slice v 64
  simp only [aux,slice,show 16*128=32*64 by decide,idem] at h ⊢
  exact h

#print axioms narrow_nodes
#print axioms narrow_cells
end
end T20.Dihedral128
