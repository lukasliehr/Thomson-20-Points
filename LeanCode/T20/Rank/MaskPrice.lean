import T20.Rank.MaskSlices
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile FaceWide

def Backed (L : Layer) (p : Position) (table : Kernel.Table) :=
  ∃ u, Columns u (original L p) ∧ Kernel.Matches u table

theorem backed_bank {P : FaceSparse.Panel} (v : Plane.Bank P) {j}
    (k : j < FaceSparse.width P * FaceSparse.width P) :
    Backed v.layer (FaceSparse.pos P j) (v.data j) :=
  ⟨_,v.cols j k,v.matching j k⟩

def replay (r : R) (f : Fin 36) (l : Scale) (p : Position) (table : Kernel.Table)
    (gs : List Compact) :=
  FaceRoot.packGroups gs (Fast.calculate (stored r f l p) (lines8 r f l p) table)

theorem of_replay {r f l p table gs L}
    (h : Backed L p table) (result : replay r f l p table gs=true) :
    ∃ u, Columns u (original L p) ∧ FaceSparse.selectedRun (stored r f l p) u gs = true := by
  obtain ⟨u,columns,matchTable⟩ := h
  refine ⟨u,columns,?_⟩
  rw [FaceSparse.selectedRun,FaceRoot.packGroups_eq]
  rw [replay,FaceRoot.packGroups_eq] at result
  have valid := Fast.calculate_ok result
  rw [patched] at valid
  exact Kernel.accepted matchTable (decoded L p u stripes columns stripes_checked) (data_bounds L p) valid

#print axioms of_replay
end
end T20.Rank.Traverse
