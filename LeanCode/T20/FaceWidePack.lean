import T20.FaceWideRepeat
namespace T20.FaceWide.Algebra
open FaceTile Finset
noncomputable section
set_option maxRecDepth 512
theorem pack_join (v : Corner → ℤ) (pos : ∀ c,0≤v c) :
    join v=(CAP.packSum step 8 (fun j => (v (Fin.ofNat 8 j)).toNat):ℤ) := by
  rw [join_spec,CAP.packSum,Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl;intro j _
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show Fin.ofNat 8 j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt),Int.toNat_of_nonneg (pos j)]
end
end T20.FaceWide.Algebra
