import T20.GeometryValData
import T20.GeometryDegreePrices

open Finset
noncomputable section
namespace T20.Valence
open Curves
def direct (z : ℝ) (k : ℕ) : List ℤ → ℝ
  | [] => 0
  | c::cs => c*CAP.Wsos.tV z k+direct z (k+1) cs

theorem direct_sum (p : List ℤ) (z : ℝ) (k : ℕ) : direct z k p =
    ∑ i : Fin p.length, ((p.getD i 0:ℤ):ℝ)*CAP.Wsos.tV z (k+i) := by
  induction p generalizing k with
  | nil => simp [direct]
  | cons h t ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [direct, List.getD, Fin.val_zero, List.getElem?_cons_zero,Option.getD_some,add_zero,
      Fin.val_succ,List.getElem?_cons_succ,ih]
    congr 1
    apply sum_congr rfl
    intro i _
    congr 2 <;> omega

theorem scaled_direct (p : List ℤ) (z : ℝ) : scaled p z=direct z 0 p/2^48 := by
  simp [scaled,direct_sum,Curves.seriesR]

theorem approx_direct (a : Curve) (t : ℝ) : a.approx t=direct (a.arg t) 0 a.terms/2^a.prec := by
  simp [Curve.approx,direct_sum,Curves.seriesR]

theorem arg_eq (t : ℝ) : arg t=GeometryRadial.arg t := by unfold arg GeometryRadial.arg; ring
end T20.Valence
