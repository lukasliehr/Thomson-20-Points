import T20.Contact.CountSumData

/-! S3 symmetry of the polynomial comparison. The binary side tags may
be sorted before choosing one of the four Bernstein boxes. -/
noncomputable section
namespace T20.Counts.Data
open T20.Rank

set_option maxHeartbeats 1500000
variable (D : Data)

theorem swap12 (x y w : Side) : D.slack x y w = D.slack y x w := by
  have hn : nEdge x y w = nEdge y x w := by simp only [nEdge, Nat.add_comm x.e.toNat y.e.toNat]
  simp only [slack,credit,hn,affine,tax,edgeSum,triSum,wedgeSum,mixed]
  ring

theorem swap23 (x y w : Side) : D.slack x y w = D.slack x w y := by
  have hn : nEdge x y w = nEdge x w y := by simp only [nEdge, Nat.add_right_comm]
  simp only [slack,credit,hn,affine,tax,edgeSum,triSum,wedgeSum,mixed]
  ring

def Compare (x y w : Side) : Prop :=
  x.allowed → y.allowed → w.allowed →
    0 ≤ 1 + 2*x.t*y.t*w.t - x.t^2 - y.t^2 - w.t^2 → 0 ≤ D.slack x y w

theorem compare12 {x y w : Side} (h : D.Compare y x w) : D.Compare x y w :=
  fun a b c d => (h b a c (by linarith only [d])).trans_eq (D.swap12 _ _ _).symm

theorem compare23 {x y w : Side} (h : D.Compare x w y) : D.Compare x y w :=
  fun a b c d => (h a c b (by linarith only [d])).trans_eq (D.swap23 _ _ _).symm

theorem checked_of_ordered
    (h : ∀ x y w : Side, x.e.toNat ≤ y.e.toNat → y.e.toNat ≤ w.e.toNat →
      x.allowed → y.allowed → w.allowed →
      0 ≤ 1 + 2*x.t*y.t*w.t - x.t^2 - y.t^2 - w.t^2 → 0 ≤ D.slack x y w) : D.Checked :=
  have hx (x y w : Side) (he : x.e.toNat ≤ y.e.toNat) : D.Compare x y w :=
    (le_total y.e.toNat w.e.toNat).elim (fun q => h _ _ _ he q)
      fun q => D.compare23 ((le_total x.e.toNat w.e.toNat).elim
        (fun p => h _ _ _ p q) fun p => D.compare12 (h _ _ _ p he))
  fun x y w => (le_total x.e.toNat y.e.toNat).elim (hx x y w) fun e => D.compare12 (hx y x w e)

end T20.Counts.Data
