import T20.GeometryValAccounting
import CAP.Schema.ThreePoint.Sphere
noncomputable section
namespace T20.Packed
open Finset T20.Inner
theorem rotate_sum {α : Type} [Fintype α] (f : I → I → α → ℝ) :
  (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ i,∑ j,f i j k :=
  (sum_congr rfl (fun i _ => sum_comm)).trans sum_comm
end T20.Packed
namespace T20.Inner
open Finset CAP.ThreePoint T20.Separation
theorem Q_nonneg {Y : Config} (ha : admissible Y) (i : I) (m : ℕ) (a : I→ℝ) :
    0≤∑ j,∑ k,a j*a k*Q m (gram Y i j) (gram Y i k) (gram Y j k) :=
  tangent_positive (Y i) (ha.2 i) ha m a
def rootPair (S : Triple) (i j : I) :=
  S i j j + S i i j + S i j i + S j i i + S j j i + S j i j

def rootMixed (S : Triple) (i j k : I) :=
  S i j k + S i k j + S j i k + S j k i + S k i j + S k j i

def rootConst (S : Triple) := ∑ i, S i i i

theorem split_pair (f : Products) :
    (∑ i, ∑ j, if i ≠ j then f i j else 0) =
      pairs (fun i j => f i j + f j i) := by
  have h (i j : I) : (if i ≠ j then f i j else 0) =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with e | e | e
    · simp [e, e.ne, e.asymm]
    · simp [e]
    · simp [e, e.ne', e.asymm]
  rw [pairs_add, pairs, pairs]
  simp only [h, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem split_triple (S : Triple) :
    (sum3 fun i j k => if Distinct3 i j k then S i j k else 0) =
      triples (rootMixed S) := by
  let s : Triple := fun i j k => S k i j + S k j i
  let f : Products := fun i j => ∑ k, if i ≠ k ∧ j ≠ k then S k i j else 0
  have h1 : (sum3 fun i j k => if Distinct3 i j k then S i j k else 0) =
      ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    rw [← sum3_perm312 fun i j k => if Distinct3 i j k then S i j k else 0]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [Distinct3, hij]
    · simp [Distinct3, hij, f, eq_comm]
  have h2 : (fun i j => f i j + f j i) = shareSum s := by
    funext i j
    simp only [f, shareSum, ← sum_add_distrib, s, and_comm]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [h1, split_pair, h2, share_identity]
  exact congrArg triples (funext fun i => funext fun j => funext fun k => by
    simp only [s, shares, rootMixed, add_comm, add_left_comm])

theorem root_identity (S : Triple) :
    rootConst S + pairs (rootPair S) + triples (rootMixed S) = sum3 S := by
  rw [sum3_split, split_triple, split_pair, split_pair, split_pair]
  unfold rootConst rootPair
  simp only [pairs_add]
  ring

/-- Factor columns evaluated at the labelled points. A feature independent
of the endpoint can be used for any label, including the root itself. -/
structure Roots where
  count : ℕ
  rank : ℕ
  amp : I → Fin count → Fin rank → I → ℝ

def Roots.S (A : Roots) (Y : Config) (i j k : I) : ℝ :=
  ∑ m, ∑ r, A.amp i m r j * A.amp i m r k * Q m (gram Y i j) (gram Y i k) (gram Y j k)

theorem Roots.pos (A : Roots) {Y : Config} (ha : admissible Y) :
    0 ≤ rootConst (A.S Y) + pairs (rootPair (A.S Y)) + triples (rootMixed (A.S Y)) := by
  rw [root_identity]
  refine sum_nonneg fun i _ => ?_
  unfold Roots.S
  rw [Packed.rotate_sum]
  refine sum_nonneg fun m _ => ?_
  rw [Packed.rotate_sum]
  exact sum_nonneg fun r _ => Q_nonneg ha i m (A.amp i m r)

end T20.Inner

