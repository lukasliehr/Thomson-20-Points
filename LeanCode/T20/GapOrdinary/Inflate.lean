import T20.SepBernTransfer

/-! Insert an empty last slot in each row and an empty last row in each
plane of a homogeneous tensor before multiplying by a trilinear form. -/
noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Finset

def group (w m : ℕ) (f : ℕ → ℕ) (q : ℕ) :=
  packSum w m (fun j => f (j + m*q))

theorem nested (w m n : ℕ) (f : ℕ → ℕ) :
    packSum w (m*n) f = packSum (w*m) n (group w m f) := by
  rw [packSum, sum_range_mul' m n]
  simp only [group, packSum, sum_mul, Nat.mul_add, pow_add, Nat.mul_assoc]

theorem index_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a + m*b < m*n := by
  calc
    a + m*b < m + m*b := Nat.add_lt_add_right ha _
    _ = m*(b+1) := by ring
    _ ≤ m*n := Nat.mul_le_mul_left m hb

theorem group_lt {w m n : ℕ} {f : ℕ → ℕ} (h : ∀ j < m*n, f j < 2^w) (i : ℕ) (hi : i<n) :
    group w m f i < 2^(w*m) :=
  packSum_lt w m _ (fun _ hj => h _ (index_lt hj hi))

def expand (w m depth X : ℕ) :=
  let next := w * (m+1)
  let rows := repack (w*m) next depth (m*m) X
  repack (next*m) (next*(m+1)) depth m rows

theorem expand_spec {w m depth : ℕ} {f : ℕ → ℕ}
    (hm : m ≤ 2^depth) (hm2 : m*m ≤ 2^depth)
    (h : ∀ j < m*m*m, f j < 2^w) :
    expand w m depth (packSum w (m*m*m) f) =
      packSum (w*(m+1)*(m+1)) m (group (w*(m+1)) m (group w m f)) := by
  rw [Nat.mul_assoc m m m] at h ⊢
  exact
    have smaller : ∀ j < m*m, group w m f j < 2^(w*(m+1)) :=
      fun j hj => (group_lt h j hj).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left w (Nat.le_succ m)))
    by rw [expand, nested w m (m*m) f, repack_spec _ _ _ _ _ hm2 (group_lt h),
      nested _ m m, repack_spec _ _ _ _ _ hm (group_lt smaller)]

end T20.GapOrdinary.Raise
