import T20.Chamber.Balances
import T20.OctaAccounting
import T20.SepLegendreFamily

namespace T20.Chamber.Price
open CaseGeometry Finset Octa.Accounting
noncomputable section

/-- Columns after evaluation at one configuration. No positivity condition is
assumed on individual entries of the rooted or harmonic matrices. -/
structure Factors where
  cols : Label → Fin 6 → ℕ
  column : Label → Fin 6 → ℕ → Label → ℝ
  spherical : Fin 18 → Label → Label → ℝ
  shares : Label → Label → Label → ℝ

namespace Factors
def root (B : Factors) (Y : Config) (z : Octa.Order.T) :=
  let (i,a,b) := z
  ∑ k : Fin 6, ∑ c ∈ range (B.cols i k),
    (B.column i k c a * B.column i k c b) *
      TerminalRooted.circle (product Y i a) (product Y i b) (product Y a b) k.val

def zone (B : Factors) (Y : Config) (i j : Label) :=
  ∑ n : Fin 18, ∑ c : Label, B.spherical n c i * B.spherical n c j *
    Rank.Zonal.legendreValue (product Y i j) (n.val+1)

def sh (B : Factors) (i j k : Label) :=
  if i<j ∧ k≠i ∧ k≠j then B.shares i j k else 0

def two (B : Factors) (Y : Config) (p : PairId) :=
  let (i,j) := Octa.Order.pair p
  (∑ k, B.sh i j k) + onPair (B.root Y) p + (B.zone Y i j + B.zone Y j i)

def three (B : Factors) (Y : Config) (t : Fin 1140) :=
  onTriple (fun z => B.sh z.1 z.2.1 z.2.2) t - onTriple (B.root Y) t

def diagonal (B : Factors) (Y : Config) :=
  (∑ i, B.root Y (i,i,i)) + ∑ i, B.zone Y i i

private theorem rearrange {α β γ : Type} (A : Finset α) (D : Finset β) (E : Finset γ)
      (p : α → β → γ → ℝ) :
      (∑ a ∈ A, ∑ b ∈ D, ∑ c ∈ E, p a b c) = ∑ c ∈ E, ∑ a ∈ A, ∑ b ∈ D, p a b c := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

theorem root_pos (B : Factors) {Y : Config} (hy : admissible Y) :
    0 ≤ (∑ i, B.root Y (i,i,i)) +
      ((∑ p,onPair (B.root Y) p) + ∑ t,onTriple (B.root Y) t) := by
  refine le_trans ?_ (Octa.Order.regroup (B.root Y)).le
  refine sum_nonneg fun i _ => ?_
  simp only [root]
  rw [rearrange]
  refine sum_nonneg fun k _ => ?_
  rw [rearrange]
  exact sum_nonneg fun c _ => TerminalRooted.physical_column univ (Y i) (hy.2 i) Y hy.2 (B.column i k c) k.val

theorem zone_pos (B : Factors) {Y : Config} (hy : admissible Y) :
    0 ≤ (∑ i,B.zone Y i i) + ∑ p : PairId, (B.zone Y (Octa.Order.pair p).1 (Octa.Order.pair p).2 +
      B.zone Y (Octa.Order.pair p).2 (Octa.Order.pair p).1) := by
  have pos : 0 ≤ ∑ i, ∑ j, B.zone Y i j := by
    unfold zone
    rw [rearrange]
    refine sum_nonneg fun n _ => ?_
    rw [rearrange]
    exact sum_nonneg fun c _ => Rank.Zonal.legendre_positive
      ⟨n.val+1,by omega⟩ univ Y hy.2 (B.spherical n c)
  rw [T20.sum_diag_cross] at pos
  rw [←pairSum (fun i j => B.zone Y i j+B.zone Y j i)]
  exact pos

theorem share_sum (B : Factors) :
    (∑ p : PairId, ∑ k, B.sh (Octa.Order.pair p).1 (Octa.Order.pair p).2 k) =
      ∑ t : Fin 1140, onTriple (fun z => B.sh z.1 z.2.1 z.2.2) t := by
  have rep (p) : onPair (fun z => B.sh z.1 z.2.1 z.2.2) p = 0 := by
    simp [onPair,Octa.Order.repeated,Fin.sum_univ_six,sh]
  have h := Octa.Order.regroup (fun z => B.sh z.1 z.2.1 z.2.2)
  change _ = (∑ i : Label,B.sh i i i) +
    ((∑ p,onPair (fun z => B.sh z.1 z.2.1 z.2.2) p) +
      ∑ t, onTriple (fun z => B.sh z.1 z.2.1 z.2.2) t) at h
  simp only [rep,sum_const_zero,zero_add] at h
  have diag : (∑ i : Label,B.sh i i i)=0 := by simp [sh]
  rw [diag,zero_add] at h
  refine Eq.trans ?_ h
  rw [←pairSum (fun i j => ∑ k,B.sh i j k)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by by_cases e : i<j <;> simp [e,sh]

theorem balance (B : Factors) {Y : Config} (hy : admissible Y) :
    (∑ t : Fin 1140,B.three Y t) - B.diagonal Y ≤ ∑ p : PairId,B.two Y p := by
  simp only [three,diagonal,two,sum_sub_distrib,sum_add_distrib]
  have z := zone_pos B hy
  simp only [sum_add_distrib] at z
  linarith only [root_pos B hy,z,share_sum B]

#print axioms balance
#print axioms root_pos

end Factors
end
end T20.Chamber.Price
