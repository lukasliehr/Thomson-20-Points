import T20.GeometryPoleSphere
import CAP.Schema.ThreePoint.Triples
noncomputable section
namespace T20.Dummy
open Finset CAP.ThreePoint
abbrev Products := I → I → ℝ
abbrev Triple := I → I → I → ℝ

def pairs (f : Products) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0
def triples (f : Triple) : ℝ := ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0

def shareSum (s : Triple) (i j : I) : ℝ :=
  ∑ k, if i ≠ k ∧ j ≠ k then s i j k else 0

def shares (s : Triple) (i j k : I) := s i j k + s i k j + s j k i

theorem share_point (s : Triple) (i j k : I) :
    (if i < j then if i ≠ k ∧ j ≠ k then s i j k else 0 else 0) =
    (if i < j ∧ j < k then s i j k else 0) +
    (if i < k ∧ k < j then s i j k else 0) +
    (if k < i ∧ i < j then s i j k else 0) := by
  simp only [ne_eq, ← Fin.val_inj, Fin.lt_def]
  split_ifs <;> first | omega | simp

theorem pairs_mono {f g : Products} (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairs f ≤ pairs g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> first | exact le_rfl | exact h i j ‹_›

theorem triples_mono {f g : Triple} (h : ∀ i j k, i < j → j < k → f i j k ≤ g i j k) :
    triples f ≤ triples g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    split_ifs with e
    · exact h i j k e.1 e.2
    · exact le_rfl

theorem pairs_add (f g : Products) :
    pairs (fun i j => f i j + g i j) = pairs f + pairs g := by
  simp only [pairs, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem triples_add (f g : Triple) :
    triples (fun i j k => f i j k + g i j k) = triples f + triples g := by
  simp only [triples, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem share_identity (s : Triple) : pairs (shareSum s) = triples (shares s) := by
  have h (i j : I) : (if i < j then shareSum s i j else 0) =
      ∑ k, (if i < j then if i ≠ k ∧ j ≠ k then s i j k else 0 else 0) := by
    by_cases e : i < j <;> simp [e, shareSum]
  simp only [pairs, h, share_point, sum_add_distrib]
  unfold shares
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (sum3_swap23 (fun i j k => if i < j ∧ j < k then s i k j else 0)))
      (sum3_perm312 (fun i j k => if i < j ∧ j < k then s j k i else 0))).trans
    (by
      rw [triples_add, triples_add]
      rfl)

/-- The two corrections allow both the inner quadratic penalty and the
additional signed force terms of the exterior certificate. -/
theorem account {Y : Family} (s M c g : Triple) (R Z e eps : Products) (C0 Z0 : ℝ)
    (hR : 0 ≤ C0 + pairs R + triples M)
    (hZ : 0 ≤ Z0 + pairs Z)
    (hp : ∀ i j, i < j → shareSum s i j + R i j + Z i j ≤
      pairEnergy Y i j + e i j + eps i j)
    (ht : ∀ i j k, i < j → j < k → c i j k + M i j k ≤
      shares s i j k + g i j k) :
    triples c - C0 - Z0 - pairs eps ≤ energy Y + pairs e + triples g := by
  have a := pairs_mono (f := fun i j => shareSum s i j + R i j + Z i j)
    (g := fun i j => pairEnergy Y i j + e i j + eps i j) hp
  have b := triples_mono (f := fun i j k => c i j k + M i j k)
    (g := fun i j k => shares s i j k + g i j k) ht
  simp only [pairs_add, share_identity, triples_add] at a b
  change _ ≤ pairs (fun i j => pairEnergy Y i j) + pairs e + triples g
  linarith only [a, b, hR, hZ]



open scoped RealInnerProductSpace
abbrev Q (m : ℕ) (u v w : ℝ) := TerminalRooted.circle u v w m
theorem rotate {α : Type} [Fintype α] (f : I→I→α→ℝ) : (∑ i,∑ j,∑ k,f i j k)=∑ k,∑ i,∑ j,f i j k :=
  (sum_congr rfl fun i _ => sum_comm).trans sum_comm
theorem Q_nonneg {Y : Family} (ha : ∀ i,‖Y i‖=1) (i : I) (m : ℕ) (a : I→ℝ) :
    0≤∑ j,∑ k,a j*a k*Q m (gram Y i j) (gram Y i k) (gram Y j k) :=
  TerminalRooted.physical_column univ (Y i) (ha i) Y ha a m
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

def Roots.S (A : Roots) (Y : Family) (i j k : I) : ℝ :=
  ∑ m, ∑ r, A.amp i m r j * A.amp i m r k * Q m (gram Y i j) (gram Y i k) (gram Y j k)

theorem Roots.pos (A : Roots) {Y : Family} (ha : ∀ i, ‖Y i‖=1) :
    0 ≤ rootConst (A.S Y) + pairs (rootPair (A.S Y)) + triples (rootMixed (A.S Y)) := by
  rw [root_identity]
  refine sum_nonneg fun i _ => ?_
  unfold Roots.S
  rw [rotate]
  refine sum_nonneg fun m _ => ?_
  rw [rotate]
  exact sum_nonneg fun r _ => Q_nonneg ha i m (A.amp i m r)




def mixedForce (X : Family) (w : Products) (i j k : I) :=
  if i=0 ∨ k=0 ∨ i=j then 0 else w i j * ⟪X j,T20.forceTerm (X i) (X k)⟫
theorem force_zero {Y : Config} (hs : stationary Y) (n : V) (s : Products) :
    sum3 (mixedForce (extend Y n) s)=0 := by
  apply sum_eq_zero
  intro i _
  cases i using Fin.cases with
  | zero => simp [mixedForce]
  | succ i =>
    apply sum_eq_zero
    intro j _
    by_cases h : i.succ=j
    · simp [mixedForce,h]
    · rw [Fin.sum_univ_succ]
      simp only [mixedForce,Fin.succ_ne_zero,h,or_false,or_true,false_or,if_true,if_false,
        Fin.cons_succ,extend,zero_add,←mul_sum,←inner_sum]
      have hr : ∑ k,forceTerm (Y i) (Y k)=0 := hs i
      rw [hr,inner_zero_right,mul_zero]

theorem corrected_pos {Y : Config} (ha : admissible Y) (hs : stationary Y) (n : V) (hn : ‖n‖=1) (A : Roots) (w : Products) :
    let X := extend Y n
    0≤rootConst (A.S X - mixedForce X w)+pairs (rootPair (A.S X-mixedForce X w))+
      triples (rootMixed (A.S X-mixedForce X w)) := by
  intro X
  have h : sum3 (A.S X-mixedForce X w)=sum3 (A.S X)-sum3 (mixedForce X w) := by simp [sum3,Pi.sub_apply,sum_sub_distrib]
  rw [root_identity,h,force_zero hs n w,sub_zero,←root_identity]
  exact A.pos (unit_extend ha hn)
end T20.Dummy
