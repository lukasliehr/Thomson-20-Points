import T20.FaceEdgePhysical
import T20.Rank.EdgeControl
namespace T20.Rank.Edge128
open Finset
open T20.FaceEdge (weight powers monomial monomial_interp endp feature cheb taylor cubic_minorant weight_nonneg)
noncomputable section
theorem column_interp (x : Fin 128) (l : Fin 11) (u : ℝ) :
    ∑ j : Fin 7, weight u j * (exactControl x j l:ℝ) =
    (scale x l:ℝ) * ∑ k : Fin 7,(powers l k:ℝ) *
        ((coord x l (left x):ℝ)+((coord x l (right x):ℝ)-(coord x l (left x):ℝ))*u)^k.val := by
  simp only [exactControl,Rat.cast_mul,Rat.cast_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← monomial_interp, mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by ring
def radialCoord (x : Fin 128) (l : Fin 11) (t : ℝ) : ℝ :=
  if l.val=0 then (t-center x)/(1-(center x:ℝ)) else if l.val≤6 then t
  else (2*t-(endp 0:ℝ)-(endp 4:ℝ))/((endp 4:ℝ)-(endp 0:ℝ))
def value (x : Fin 128) (l : Fin 11) (t : ℝ) :=
  (scale x l:ℝ) * ∑ k : Fin 7, (powers l k:ℝ) * (radialCoord x l t)^k.val

private theorem coord_interp (x : Fin 128) (l : Fin 11) (u : ℝ) :
    (coord x l (left x):ℝ)+((coord x l (right x):ℝ)-(coord x l (left x):ℝ))*u =
      radialCoord x l ((left x:ℝ)+((right x:ℝ)-(left x:ℝ))*u) := by
  unfold coord radialCoord; split_ifs <;> push_cast <;> ring

private theorem formula (x : Fin 128) (l : Fin 11) (t r : ℝ) :
    value x l t = if l.val=0 then (root x:ℝ)/2*taylor ((t-center x)/(1-(center x:ℝ))) else feature l t r := by
  fin_cases l <;> norm_num [value,radialCoord,feature,powers,scale,cheb,taylor,Fin.sum_univ_succ,Harmonic.leg,
    CAP.Wsos.qV,CAP.Wsos.qPair,Nat.factorial] <;> ring <;> simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cell_parameters : ∀ x : Fin 128, left x < right x ∧ center x < 1 ∧
    -(1/2:ℚ) ≤ (left x-center x)/(1-center x) ∧ (right x-center x)/(1-center x) ≤ 1/2 ∧
    (root x)^2*(2-2*center x)≤1 := by decide +kernel

theorem signed_cell (x : Fin 128) (hf : Floors x) (u t r : ℝ) (hu : 0≤u) (hv : u≤1)
    (atCell : t=(left x:ℝ)+((right x:ℝ)-(left x:ℝ))*u) (hr : 0<r) (ch : r^2=2-2*t)
    (g : Fin 11 → ℤ) (g0 : 0≤g 0) :
    ∑ j, weight u j * (∑ l, (g l:ℝ)*(stored x j l:ℝ) + ∑ l, ((min 0 (g l):ℤ):ℝ)) ≤
      ∑ l,(g l:ℝ)*(2^26*feature l t r) := by
  have H := cell_parameters x
  have hL : (left x:ℝ) < right x := by exact_mod_cast H.1
  have hC : (center x:ℝ) < 1 := by exact_mod_cast H.2.1
  have key : (root x:ℝ)^2*(2-2*(center x:ℝ))≤1 := by exact_mod_cast H.2.2.2.2
  have box : (left x:ℝ) ≤ t ∧ t ≤ (right x:ℝ) := by
    rw [atCell]; constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hL.le) hu,
      mul_nonneg (sub_nonneg.mpr hL.le) (sub_nonneg.mpr hv)]
  have dom : -(1/2:ℝ) ≤ (t-center x)/(1-(center x:ℝ)) ∧ (t-center x)/(1-(center x:ℝ)) ≤ 1/2 := by
    have hl : -(1/2:ℝ) ≤ ((left x:ℝ)-center x)/(1-(center x:ℝ)) := by
      have v := (Rat.cast_le (K:=ℝ)).2 H.2.2.1
      push_cast at v; exact v
    have hh : ((right x:ℝ)-center x)/(1-(center x:ℝ)) ≤ 1/2 := by
      have v := (Rat.cast_le (K:=ℝ)).2 H.2.2.2.1
      push_cast at v; exact v
    exact ⟨hl.trans (div_le_div_of_nonneg_right (by linarith [box.1]) (by linarith)),
      (div_le_div_of_nonneg_right (by linarith [box.2]) (by linarith)).trans hh⟩
  calc
    _ ≤ ∑ j, weight u j * (∑ l, (g l:ℝ)*(2^26*(exactControl x j l:ℝ))) := by
      apply sum_le_sum; intro j _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg u hu hv j)
      rw [← sum_add_distrib]
      exact sum_le_sum fun l _ => PairFloor.signedLower (g l) _ _ (by exact_mod_cast (hf j l).1) (by exact_mod_cast (hf j l).2.le)
    _ = ∑ l, (g l:ℝ)*(2^26*value x l t) := by
      simp only [mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro l _
      rw [show value x l t = ∑ j, weight u j*(exactControl x j l:ℝ) by rw [column_interp,coord_interp,← atCell]; rfl,mul_sum,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      apply sum_le_sum; intro l _
      rw [formula x l t r]; split
      · rename_i h
        have el : l=0 := Fin.ext h
        subst l
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cubic_minorant _ _ _ _ hC hr ch key dom) (by positivity)) (by exact_mod_cast g0)
      · exact le_rfl
#print axioms signed_cell
end
end T20.Rank.Edge128
