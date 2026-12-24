import T20.OctaPairReceipt

namespace T20.Octa.PairExpansion
open TerminalMinorant Marked CaseGeometry TerminalDomain Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem zonal_gram_from_row (i j : Fin 20) (matchRow : ZonalMatch i j) (k : Fin 12) :
    (PairData.zonalPair[12*pairIndex i j+k.val]!:ℝ)/2^92 =
       ∑ c : Fin 20, zonalWeight k c i * zonalWeight k c j := by
  rw [matchRow k,Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro c _
  simp only [zonalWeight,Z,Int.cast_mul]
  ring

private theorem cast_eval (p : List ℤ) (d : Nat) (x : ℝ) :
    ev x (fromInt p d) = Rank.Zonal.eval x p / d := by
  induction p with
  | nil => simp [fromInt,ev,Rank.Zonal.eval]
  | cons a p ih =>
    simp only [fromInt,List.map_cons,ev,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Rank.Zonal.eval]
    change _ + x * ev x (fromInt p d) = _
    rw [ih]
    push_cast
    ring

private theorem width (i j : Fin 20) (ij : i < j) : (data i j).lo < (data i j).hi := by
  have small : ∀ k : Fin 86, pairRows[k.val]!.lo < pairRows[k.val]!.hi := by decide +kernel
  have ids : ∀ i j : Fin 20, i<j → pairId i j < 86 := by decide +kernel
  exact small ⟨_,ids i j ij⟩

theorem physical_eval (i j : Fin 20) (ij : i < j) (t : ℝ) :
    ev (normCoord i j t) (physical i j) = t := by
  have ne : ((data i j).hi:ℝ)-(data i j).lo ≠ 0 := (sub_pos.mpr ((Rat.cast_lt (K:=ℝ)).mpr (width i j ij))).ne'
  simp [physical,ev,normCoord]
  field_simp [ne]; ring

theorem zonal_expansion_of_row (Y : Config) (i j : Fin 20) (ij : i<j) (matchRow : ZonalMatch i j) (k : Fin 12) :
    ev (normCoord i j (product Y i j)) (zonal i j k) =
    2*∑ c : Fin 20, (zonalWeight k c i*zonalWeight k c j)*(zFormula k).val (product Y i j) := by
  simp only [zonal,ev_scale,ev_compose,physical_eval _ _ ij,cast_eval,Rank.Zonal.Formula.val,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_intCast]
  rw [← sum_mul,← zonal_gram_from_row i j matchRow k]
  ring

#print axioms zonal_expansion_of_row
end
end T20.Octa.PairExpansion
