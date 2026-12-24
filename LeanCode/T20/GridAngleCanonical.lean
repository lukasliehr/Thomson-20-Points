import T20.GridAngleRows
namespace T20.GridAngle
noncomputable section
def cutWord (row : ℕ) (k : ℕ) := (row >>> (32*k)) &&& (2^32-1)
def orderedRow (m i j row : ℕ) := CAP.frcN row fun r =>
  CAP.Enum.allBelow (fun k => if j ≤ k then verified m i j k (cutWord r k) else true) (4*m+1)
def Bound (n : ℕ) (x : ℝ) := (n:ℝ)/S < Real.arccos x ∧ Real.arccos x < ((n:ℝ)+1)/S
def canonical (bank : ℕ → ℕ → ℕ) (i j k : ℕ) := cutWord (bank i (min j k)) (max j k)
theorem physical_swap (m i j k : ℕ) : physical m i j k = physical m i k j := by
  unfold physical; rw [mul_comm (knot m j) (knot m k), mul_comm (1-(knot m j)^2)]
theorem ordered_sound {m i j r k : ℕ} (h : orderedRow m i j r = true) (hk : k < 4*m+1) (hjk : j ≤ k) :
    Bound (cutWord r k) (physical m i j k) := by
  change CAP.Enum.allBelow (fun k => if j ≤ k then verified m i j k (cutWord r k) else true) (4*m+1) = true at h
  have v := (CAP.Enum.allBelow_iff _ _).mp h k hk
  simp only [hjk,if_true] at v
  exact sound v

theorem fromCanonical {m : ℕ} (bank : ℕ → ℕ → ℕ)
    (h : ∀ (i j : Fin (4*m+1)), orderedRow m i.val j.val (bank i.val j.val) = true)
    (i j k : Fin (4*m+1)) : Bound (canonical bank i.val j.val k.val) (physical m i.val j.val k.val) := by
  unfold canonical
  rcases le_total j.val k.val with jk | kj
  · rw [min_eq_left jk,max_eq_right jk]
    exact ordered_sound (h i j) k.isLt jk
  · rw [min_eq_right kj,max_eq_left kj,physical_swap]
    exact ordered_sound (h i k) j.isLt kj

def linked (bank : ℕ → ℕ → ℕ) (stride i j k r : ℕ) : Bool :=
  decide (angularWord r k 0 = canonical bank (stride*i) (stride*j) (stride*k)) &&
  decide (angularWord r k 1 = canonical bank (stride*j) (stride*k) (stride*i)) &&
  decide (angularWord r k 2 = canonical bank (stride*k) (stride*i) (stride*j))
def linkedRow (bank : ℕ → ℕ → ℕ) (m stride i j raw : ℕ) : Bool :=
  CAP.frcN raw fun r => CAP.Enum.allBelow (fun k => linked bank stride i j k r) (4*m+1)

theorem readLink {bank : ℕ → ℕ → ℕ} {m stride i j k raw : ℕ}
    (h : linkedRow bank m stride i j raw=true) (hk : k<4*m+1) :
    angularWord raw k 0 = canonical bank (stride*i) (stride*j) (stride*k) ∧
    angularWord raw k 1 = canonical bank (stride*j) (stride*k) (stride*i) ∧
    angularWord raw k 2 = canonical bank (stride*k) (stride*i) (stride*j) := by
  change CAP.Enum.allBelow (fun k => linked bank stride i j k raw) (4*m+1)=true at h
  have t := (CAP.Enum.allBelow_iff _ _).mp h k hk
  simp only [linked,Bool.and_eq_true_iff,decide_eq_true_eq] at t
  exact ⟨t.1.1,t.1.2,t.2⟩
end
end T20.GridAngle
