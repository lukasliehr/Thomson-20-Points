import T20.Chamber.Exclusion
import T20.Rank.SharedProofs
namespace T20.Chamber.Move
open Finset CaseGeometry FaceBinning
noncomputable section

theorem pair_cap {r : Row} {Y : Config} (a : Eligible r Y)
    {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    product Y i j + product Y i k < 1.53 := by
  have h : (product Y i j + product Y i k) / 2 < 0.765 :=
    Valence.twoSpokes_le_of_valid Valence.twoValid a.1 a.2.1 a.2.2.2 ij ik jk
  linarith only [h]

def room (s x y : ℕ) :=
  decide (GridAngle.knotNum s x + GridAngle.knotNum s y < 1530000*s)

theorem room_ok {r : Row} {Y : Config} (a : Eligible r Y)
    {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {s x y : ℕ} (pos : 0 < s)
    (h : (qk s x:ℝ) ≤ product Y i j) (g : (qk s y:ℝ) ≤ product Y i k) :
    room s x y = true := by
  have lt := (add_le_add h g).trans_lt (pair_cap a ij ik jk)
  simp only [qk,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat,←add_div] at lt
  have v := (div_lt_iff₀ (by positivity : (0:ℝ) < 1000000*s)).mp lt
  have b : (GridAngle.knotNum s x : ℝ) + GridAngle.knotNum s y < 1530000*(s:ℝ) := by
    linarith only [v]
  exact decide_eq_true (by exact_mod_cast b)

#print axioms room_ok
end
end T20.Chamber.Move
