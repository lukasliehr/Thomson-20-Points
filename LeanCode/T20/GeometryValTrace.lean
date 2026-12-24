import T20.GeometryValAnalytic

/-! Trace accounted for once and evenly across the 16 other labels. -/
noncomputable section
namespace T20.Rank.Zonal
open scoped RealInnerProductSpace
theorem leg_one (i : Fin 18) : (leg i).val 1=1 :=
  (bank_value ⟨i.val+1,by have := i.isLt; omega⟩ 1).symm.trans (legendre_one _)
theorem leg_psd (i : Fin 18) {Y : Config} (ha : admissible Y) :
    Separation.PosKernel (fun j k => (leg i).val (Separation.gram Y j k)) := by
  intro w
  simpa only [leg,Separation.gram,←bank_value] using
    (legendre_positive ⟨i.val+1,by have := i.isLt; omega⟩ Finset.univ Y ha.2 w)
end T20.Rank.Zonal
namespace T20.Valence.Data

open Finset T20.Inner Rank T20.Separation

variable (D : Data) (Y : Config)

def Z (i j : I) := D.zval (D.classes i) (D.classes j) (gram Y i j)
def T (i : I) := D.trace (D.classes i)

theorem Z_symm (i j : I) : D.Z Y i j = D.Z Y j i := by
  simp only [Z, zval, gram, real_inner_comm (Y i) (Y j), mul_comm]

theorem Z_diag (ha : admissible Y) (i : I) : D.Z Y i i = D.T i := by
  simp [Z, T, zval, trace, gram, ha.2, Zonal.leg_one, sq]

theorem Z_pos (ha : admissible Y) : 0 ≤ ∑ i, ∑ j, D.Z Y i j := by
  simp only [Z,zval]
  rw [Packed.rotate_sum]
  refine sum_nonneg fun m _ => ?_
  rw [Packed.rotate_sum]
  exact sum_nonneg fun r _ => Zonal.leg_psd m ha
    (fun i => D.zcol (D.classes i) m r)

theorem zone_pos (ha : admissible Y) : 0≤0+pairs (D.zpair Y) := by
  have hr := T20.Rank.Zonal.signed_charge (D.Z Y) D.T (D.Z_diag Y ha) (D.Z_pos Y ha)
  have sym (i j : I) : D.zpair Y i j = D.zpair Y j i := by
    change D.Z Y i j+(D.T i+D.T j)/38 = D.Z Y j i+(D.T j+D.T i)/38
    rw [D.Z_symm Y i j,add_comm (D.T i) (D.T j)]
  have eq := split_pair (D.zpair Y)
  have hr' : 0≤∑ i,∑ j,if i≠j then D.zpair Y i j else 0 := by
    simpa only [ite_not,zpair,zone,Z,T] using hr
  rw [eq] at hr'
  have : (fun i j => D.zpair Y i j+D.zpair Y j i) = (fun i j => D.zpair Y i j+D.zpair Y i j) :=
    funext fun i => funext fun j => congrArg (D.zpair Y i j+·) (sym j i)
  rw [this,pairs_add] at hr'
  linarith only [hr']
end T20.Valence.Data
