import T20.NumericBall
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace T20.Numeric

def seedNum : Fin 3 → ℕ := ![
  693485885254211272835960018493585443720259843812118478223409298171481210628024317055365651949980439257244409,
  542222275730387438305678766229507604653958651363467261991807342078664724994738310514021562245663311896665741,
  819236563819940216450757464170707891117719469315025829047929788997548111692671568520492406959358183896587532]

def seedDen : ℕ := 10^108

def lowerMilli : Fin 3 → ℕ := ![693, 542, 819]

noncomputable def seed (i : Fin 3) : ℝ := (seedNum i : ℝ) / seedDen

/-- Every coordinate of the exact decimal seed is more than 0.0001 from each face (C01). -/
theorem seedMargin (i : Fin 3) :
    lowerMilli i / (1000 : ℝ) + 0.0001 < seed i ∧
      seed i + 0.0001 < (lowerMilli i + 1) / (1000 : ℝ) := by
  fin_cases i <;> norm_num [seed, seedNum, seedDen, lowerMilli, Matrix.cons_val]

/-- The coordinates in the narrow C01 root enclosure are represented by
    seed + (2u-1) / 10^104, with 0 ≤ u ≤ 1. -/
noncomputable def narrow (i : Fin 3) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) : Value :=
  let U : Value := ⟨CAP.Interval.hullB precision offset 0 1, u,
    CAP.Interval.hullB_sound precision offset 0 1 (by simpa using hu.1) (by simpa using hu.2)⟩
  (Value.rat (seedNum i) seedDen).add
    ((Value.rat 1 (10^104)).mul (((Value.nat 2).mul U).sub (Value.nat 1)))

#print axioms seedMargin
end T20.Numeric
