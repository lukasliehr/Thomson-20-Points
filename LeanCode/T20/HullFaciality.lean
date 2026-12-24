import T20.HullCliqueTile
import T20.GeometrySupportedCycle
import T20.GeometryPoleStarBound
namespace T20.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem Faceted.empty_of_three_spokes {Y : Config} (A : Faceted Y) (hy : admissible Y)
    (hs : stationary Y) (hu : energy Y≤150.881568334)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.798 < inner ℝ n (Y i))
    (star : Valence.starMark.Valid Valence.star) {i j k : Label} (cy : triangle A.mask i j k) :
    EmptyCycle Y i j k := by
  obtain ⟨ij,jk,ki,eij,ejk,eki⟩ := cy
  let f : Fin 3 → Label := ![i,j,k]
  have distinct : Function.Injective f := by
    intro a b eq
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact False.elim (ij eq) | exact False.elim (ij eq.symm) | exact False.elim (jk eq) |
        exact False.elim (jk eq.symm) | exact False.elim (ki eq) | exact False.elim (ki eq.symm)
  have edges (a b : Fin 3) (ab : a≠b) : ∃ t∈A.tiles, f a∈t ∧ f b∈t := by
    apply ((A.edge (f a) (f b)).mp _).2
    fin_cases a <;> fin_cases b <;>
      first | exact (ab rfl).elim | exact eij | exact ejk | exact eki |
        exact (A.mask_sym _ _).trans eij | exact (A.mask_sym _ _).trans ejk | exact (A.mask_sym _ _).trans eki
  intro l il jl kl x y z xp yp zp eq
  have above : (∑ a : Fin 3, ⟪Y l,Y (f a)⟫) ≤ 2.247 := by
    have sum := Valence.threeSpokes_le_of_valid star hy hs hu il.symm jl.symm kl.symm ij ki.symm jk
    change (⟪Y l,Y i⟫+⟪Y l,Y j⟫+⟪Y l,Y k⟫)/3 < 0.749 at sum
    rw [Fin.sum_univ_three]
    change ⟪Y l,Y i⟫+⟪Y l,Y j⟫+⟪Y l,Y k⟫≤2.247
    linarith only [sum]
  let w : Fin 3 → ℝ := ![x,y,z]
  have ne (a : Fin 3) : l≠f a := by fin_cases a <;> first | exact il.symm | exact jl.symm | exact kl.symm
  have wp (a : Fin 3) : 0<w a := by fin_cases a <;> first | exact xp | exact yp | exact zp
  apply GeometrySupportAngle.no_label_in_cycle_le hy hs hu A cap f distinct edges ne above w wp (k:=1) (by norm_num)
  rw [Fin.sum_univ_three,one_smul]; exact eq.symm

theorem Faceted.all_cliques_facial {Y : Config} (A : Faceted Y) (hy : admissible Y)
    (hs : stationary Y) (hu : energy Y≤150.881568334)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.798 < inner ℝ n (Y i))
    (star : Valence.starMark.Valid Valence.star) : faces A.mask⊆A.tiles := by
  intro s member
  obtain ⟨sz,adj⟩ := mem_filter.mp member
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp sz).2
  have cy : triangle A.mask i j k := ⟨ij,jk,ik.symm,adj i (by simp) j (by simp) ij,adj j (by simp) k (by simp) jk,
    adj k (by simp) i (by simp) ik.symm⟩
  exact A.cycle_tile hy cap cy (A.empty_of_three_spokes hy hs hu cap star cy)
#print axioms Faceted.all_cliques_facial
end
end T20.CaseGeometry
