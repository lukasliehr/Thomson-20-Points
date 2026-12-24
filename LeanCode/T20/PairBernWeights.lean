import T20.PairBernPhysical
namespace T20.Pair.Bern
open Finset CAP.Bernstein

structure Model (d s k : Nat) (r : ℝ) where
  weight : Fin 14 → ℝ
  coeff : Fin 7 → Fin 14 → ℝ
  nonneg : ∀ j, 0≤weight j
  total : ∑ j, weight j = 1
  lower : ∀ l j, (qdigit ((T20.Pair.tables d)[7*s+l.val]!) k j.val : ℝ) ≤ coeff l j
  upper : ∀ l j, coeff l j < (qdigit ((T20.Pair.tables d)[7*s+l.val]!) k j.val : ℝ)+1
  average : ∀ l, ∑ j, weight j * coeff l j = 2^26 * (numerator l r / r)

private theorem realFloor {q n b : ℤ} (h : ExactFloor q n b) :
    (q:ℝ) ≤ (2:ℝ)^26*n/b ∧ (2:ℝ)^26*n/b < (q:ℝ)+1 := by
  have hd : (0:ℝ)<b := by exact_mod_cast h.1
  exact ⟨(le_div_iff₀ hd).mpr (by exact_mod_cast h.2.1), (div_lt_iff₀ hd).mpr (by exact_mod_cast h.2.2)⟩

noncomputable def model {d s k : Nat} (ok : segmentCheck d s k = true) (r u v : ℝ)
    (hr : 0<r) (hu : 0≤u) (hv : 0≤v) (huv : u+v=1)
    (he : (edge d s k:ℝ)*u+(edge d s (k+1):ℝ)*v=(scale d:ℝ)*r) : Model d s k r := by
  let A := edge d s k; let B := edge d s (k+1); let D := scale d
  let H : ℝ := (D:ℝ)^13 * (4096*r)
  let a (j : Nat) : ℝ := den A B D j
  let b (l j : Nat) : ℝ := num A B D l j
  let p := hw 13 u v
  have hD : (0:ℝ)<D := by dsimp [D,scale]; positivity
  have hH : 0<H := by dsimp [H]; positivity
  have floor (l : Fin 7) (j : Fin 14) := from_segment l.isLt j.isLt ok
  have ha (j : Fin 14) : 0 < a j := by
    dsimp only [a, A, B, D]
    exact_mod_cast (floor 0 j).1
  have hs : ∑ j : Fin 14, a j * p j = H := by
    rw [Fin.sum_univ_eq_sum_range (fun j => a j*p j) 14]
    exact sum_den A B D r u v huv he
  have hn (l : Fin 7) : ∑ j : Fin 14, b l j * p j = (D:ℝ)^13*(4096*numerator l r) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => b l j*p j) 14,← value_eq l r]
    exact sum_num A B D ⟨l.val,by omega⟩ r u v huv he
  refine ⟨fun j => a j*p j/H, fun l j => 2^26*b l j/a j, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hw0 : 0≤p j := by dsimp [p,hw]; positivity
    exact div_nonneg (mul_nonneg (ha j).le hw0) hH.le
  · rw [← sum_div, hs, div_self hH.ne']
  · intro l j; exact (realFloor (floor l j)).1
  · intro l j; exact (realFloor (floor l j)).2
  · intro l
    calc
      _ = (2^26/H) * (∑ j : Fin 14, b l j * p j) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; field_simp [(ha j).ne',hH.ne'] <;> ring
      _ = _ := by rw [hn]; dsimp [H]; field_simp [hD.ne',hr.ne'] <;> ring
end T20.Pair.Bern
