import T20.OctaLedger
import T20.OctaPairData
import T20.TerminalDomain

namespace T20.Octa
open TerminalDomain TerminalMinorant CaseGeometry
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def pairId (i j : Fin 20) : Nat := pairEntry[pairIndex i j]!
def data (i j : Fin 20) := pairRows[pairId i j]!

private theorem matchingPairs : ∀ i j : Fin 20, i < j →
    pairId i j < 86 ∧ ((data i j).lo,(data i j).hi) = boxOcta[pairIndex i j]! ∧ (data i j).lo < (data i j).hi := by decide +kernel

theorem pairBox {Y : Config} (h : Hull mask5 Y) (i j : Fin 20) (hij : i < j) :
    product Y i j ∈ Set.Icc ((data i j).lo:ℝ) ((data i j).hi:ℝ) := by
  have hb := octa_domain Y h i j hij
  rw [← (matchingPairs i j hij).2.1] at hb
  exact hb

def normCoord (i j : Fin 20) (t : ℝ) :=
  (2*t-((data i j).lo:ℝ)-(data i j).hi)/(((data i j).hi:ℝ)-(data i j).lo)

theorem normalized {Y : Config} (h : Hull mask5 Y) (i j : Fin 20) (ij : i < j) :
    normCoord i j (product Y i j) ∈ Set.Icc (-1:ℝ) 1 := by
  obtain ⟨lo,hi⟩ := pairBox h i j ij
  have width : 0 < ((data i j).hi:ℝ)-(data i j).lo := sub_pos.mpr ((Rat.cast_lt (K:=ℝ)).mpr (matchingPairs i j ij).2.2)
  exact ⟨(le_div_iff₀ width).mpr (by linarith only [lo]),(div_le_iff₀ width).mpr (by linarith only [hi])⟩

def coords (t : Fin 1140) : Fin 20 × Fin 20 × Fin 20 :=
  let r := role t
  (Fin.ofNat 20 r.1,Fin.ofNat 20 r.2.1,Fin.ofNat 20 r.2.2.1)

def lexRank (i j k : Fin 20) :=
    1140 - (20-i.val).choose 3 + ((19-i.val).choose 2-(20-j.val).choose 2) + (k.val-j.val-1)

theorem triples_covered : (∀ t : Fin 1140, let (i,j,k) := coords t
      i < j ∧ j < k ∧ lexRank i j k = t.val) ∧
    (∀ i j k : Fin 20, i<j → j<k → coords (Fin.ofNat 1140 (lexRank i j k)) = (i,j,k)) := by decide +kernel

def axisPair (t : Fin 1140) (n : Nat) : Fin 20 × Fin 20 :=
  let (i,j,k) := coords t
  if n=0 then (i,j) else if n=1 then (i,k) else (j,k)

def coordinate (t : Fin 1140) (n : Nat) (Y : Config) :=
  let (i,j) := axisPair t n
  normCoord i j (product Y i j)

def residual (t : Fin 1140) (Y : Config) :=
  let r := (role t).2.2.2.2
  (coeffTable[rowId t]!).eval (coordinate t r.1 Y) (coordinate t r.2.1 Y) (coordinate t r.2.2 Y)

theorem labelled_residual {Y : Config} (h : Hull mask5 Y) (t : Fin 1140) : (floor t:ℝ)/10^24 ≤ residual t Y := by
  have ab : (coords t).1 < (coords t).2.1 := (triples_covered.1 t).1
  have bc : (coords t).2.1 < (coords t).2.2 := (triples_covered.1 t).2.1
  have cube (n : Nat) : coordinate t n Y ∈ Set.Icc (-1:ℝ) 1 := by
    rcases eq_or_ne n 0 with h₀|h₀
    · simpa [coordinate,axisPair,h₀] using normalized h _ _ ab
    rcases eq_or_ne n 1 with h₁|h₁
    · simpa [coordinate,axisPair,h₁] using normalized h _ _ (ab.trans bc)
    · simpa [coordinate,axisPair,h₀,h₁] using normalized h _ _ bc
  exact residual_lower t (cube _) (cube _) (cube _)

def totalPrice (Y : Config) : ℝ := ∑ i : Fin 20, ∑ j : Fin 20, if i<j then price (data i j) (product Y i j) else 0
def loss : ℚ := ∑ i : Fin 20, ∑ j : Fin 20, if i<j then (data i j).loss else 0

theorem total_price {Y : Config} (hy : admissible Y) (h : Hull mask5 Y) : totalPrice Y - loss ≤ energy Y := by
  have one (i j : Fin 20) (ij : i < j) : price (data i j) (product Y i j) - (data i j).loss ≤ ‖Y i-Y j‖⁻¹ := by
    have hh := single_pair_bound ⟨pairId i j,(matchingPairs i j ij).1⟩ (product Y i j) (pairBox h i j ij)
    have hn := norm_sub_sq_real (Y i) (Y j)
    rw [hy.2 i,hy.2 j] at hn
    have ss : 2-2*product Y i j = ‖Y i-Y j‖^2 := by unfold product; linarith only [hn]
    simpa [data,ss,Real.sqrt_sq (norm_nonneg _)] using hh
  unfold totalPrice loss energy
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => by split_ifs with hij <;> simp_all

private theorem budget : (150883431334061779539:ℚ)/10^18 ≤ (tripleFloorSum:ℚ)/10^24-traceCost-loss := by decide +kernel

/-- The remaining factor identity must compare the actual table of 190 pair polynomials
with the 1,140 labelled residual evaluations. All scalar lower bounds apply on the hull. -/
theorem energy_lower {Y : Config} (hy : admissible Y) (h : Hull mask5 Y)
    (factors : (∑ t : Fin 1140, residual t Y) - traceCost ≤ totalPrice Y) :
    150.883431334061779539 ≤ energy Y := by
  have ht := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ:Finset (Fin 1140))) => labelled_residual h t)
  rw [← Finset.sum_div,← Int.cast_sum,sumFloors] at ht
  have bound := (Rat.cast_le (K:=ℝ)).mpr budget
  push_cast at bound
  linarith only [ht,bound,factors,total_price hy h]

#print axioms energy_lower
end
end T20.Octa
