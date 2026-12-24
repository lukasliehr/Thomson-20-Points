import T20.Rank.Tile
namespace T20.Rank.Tile
open Finset CaseGeometry Faces
noncomputable section

/-- Exact addresses of the angular and dihedral entries in a 952-word record. -/
structure Aligned (r : R) (f : Fin 36) (d : FaceCell.Data) : Prop where
  mu : ∀ a, d.mu a = matrixWord r (500+(tip r f a).val)
  lam : ∀ k, d.lam k = Tile.lam r (pick r f (axis k)) (exponent k)

theorem angle_terms {r : R} {f : Fin 36} {d : FaceCell.Data} (h : Aligned r f d) (Y : Config) :
    (∑ a,(d.mu a:ℝ)*theta r Y f a)/2^50 =
      ∑ a, anglePrice r (tip r f a) * angleAt (graph r) Y (corner36 f a) := by
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [h.mu]
  unfold theta anglePrice
  ring

theorem dihedral_terms {r : R} {f : Fin 36} {d : FaceCell.Data} (h : Aligned r f d) (Y : Config) :
    (∑ k,(d.lam k:ℝ)*chi r Y f k)/2^50 =
      ∑ a, dihedral r Y (pick r f a) * chiAt (graph r) Y (corner36 f a) := by
  rw [← (finProdFinEquiv : A × J ≃ K).sum_comp (fun k => (d.lam k:ℝ)*chi r Y f k),
    Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div,dihedral,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [h.lam,chi,(indexing a j).1,(indexing a j).2]
  ring

theorem account {r : R} {f : Fin 36} {d : FaceCell.Data} (h : Aligned r f d) (Y : Config) :
    localPrice r Y (transfer r Y) (dihedral r Y) f =
      (∑ a,radial r Y f a) +
      ((∑ a,(d.mu a:ℝ)*theta r Y f a) - ∑ k,(d.lam k:ℝ)*chi r Y f k)/2^50 := by
  rw [sub_div,angle_terms h,dihedral_terms h]
  rw [←sum_sub_distrib,←sum_add_distrib]
  unfold localPrice
  refine sum_congr rfl fun a _ => ?_
  by_cases hs : sign (graphId (fileFor r)) (corner36 f a) = 0 <;>
    simp only [radial,tip,pick,graph,hs,↓reduceIte] <;> ring!

#print axioms account
end
end T20.Rank.Tile
