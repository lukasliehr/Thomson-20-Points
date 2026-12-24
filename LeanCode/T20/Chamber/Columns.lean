import T20.Chamber.Decomposition
import T20.OctaTrace

namespace T20.Chamber.Price
open CaseGeometry Finset TerminalChebyshev
noncomputable section

/-- All columns are rescaled to denominator 2^46. The sixth degree slot
and unused Legendre orders can be zero without changing the PSD argument. -/
structure Matrices where
  cols : Label → Fin 6 → ℕ
  center : Label → ℕ
  features : Label → Fin 6 → Label → Fin 6 → ℕ
  zones : Fin 18 → Label → ℕ
  splits : PairId → Label → ℕ

namespace Matrices

def axis (W : Certificate) (Y : Config) (i j : Label) :=
  W.argument Y (label (min i j) (max i j))

def beta (D : Matrices) (i : Label) (k : Fin 6) (j : Label) (c : ℕ) (s : ℝ) :=
  ∑ a : Fin 6, (Octa.sdig 64 (D.features i k j a) c : ℝ)/2^46 * mode a.val s

def atRoot (D : Matrices) (W : Certificate) (Y : Config) (i : Label) (k : Fin 6)
    (c : ℕ) (j : Label) : ℝ :=
  if i=j then (if k=0 then (Octa.sdig 64 (D.center i) c:ℝ)/2^46 else 0)
  else D.beta i k j c (axis W Y i j)

def factors (D : Matrices) (W : Certificate) (Y : Config) : Factors where
  cols := D.cols
  column := D.atRoot W Y
  spherical n c i := (Octa.sdig 64 (D.zones n i) c:ℝ)/2^46
  shares i j k := ∑ a : Fin 11, (Octa.sdig 64 (D.splits (label i j) k) a:ℝ)/2^46 *
    mode a.val (W.argument Y (label i j))

def centerMass (D : Matrices) (i : Label) : ℤ :=
  ∑ c ∈ range (D.cols i 0), (Octa.sdig 64 (D.center i) c)^2

def sphericalMass (D : Matrices) (i : Label) : ℤ :=
  ∑ n : Fin 18, ∑ c : Label, (Octa.sdig 64 (D.zones n i) c)^2

def cost (D : Matrices) : ℤ := (∑ i,D.centerMass i) + ∑ i,D.sphericalMass i

theorem center_eq (D : Matrices) (W : Certificate) (Y : Config) (i : Label) :
    (D.factors W Y).root Y (i,i,i) = (D.centerMass i:ℝ)/2^92 := by
  simp only [Factors.root,factors,atRoot,if_true]
  rw [sum_eq_single (0:Fin 6)]
  · simp only [if_true,TerminalRooted.circle,mul_one,centerMass,
      Int.cast_sum,Int.cast_pow,sum_div]
    refine sum_congr rfl fun _ _ => ?_
    ring
  · intro k _ ne
    simp only [if_neg ne,zero_mul,sum_const_zero]
  · simp

theorem spherical_eq (D : Matrices) (W : Certificate) {Y : Config} (hy : admissible Y) (i : Label) :
    (D.factors W Y).zone Y i i = (D.sphericalMass i:ℝ)/2^92 := by
  have diag : product Y i i=1 := by rw [product,real_inner_self_eq_norm_sq,hy.2];norm_num
  simp only [Factors.zone,factors,sphericalMass,Int.cast_sum,Int.cast_pow,sum_div,diag]
  refine sum_congr rfl fun n _ => sum_congr rfl fun c _ => ?_
  rw [Rank.Zonal.legendre_one ⟨n.val+1,by omega⟩]
  ring

theorem diagonal_eq (D : Matrices) (W : Certificate) {Y : Config} (hy : admissible Y) :
    (D.factors W Y).diagonal Y = (D.cost:ℝ)/2^92 := by
  simp only [Factors.diagonal,center_eq,spherical_eq D W hy,cost,Int.cast_add,Int.cast_sum,
    add_div,sum_div]

#print axioms diagonal_eq
end Matrices
end
end T20.Chamber.Price
