import T20.GeometryCap798Result
import T20.GeometryPoleStarResult
import T20.HullFaciality
import T20.HullEulerPhysical
import T20.HullLowerDegree
namespace T20.CaseGeometry.Faceted
open Finset
noncomputable section

theorem cap798 {Y : Config} (hy : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334) :
    ∀ n : V, ‖n‖=1 → ∃ i,0.798 < inner ℝ n (Y i) := by
  simpa only [show (798/1000:ℝ)=0.798 by norm_num] using Dummy.support798_of_valid Dummy.actual798 hy hs hu

theorem all_faces {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) : faces A.mask ⊆ A.tiles :=
  A.all_cliques_facial hy hs hu (cap798 hy hs hu) Valence.starValid

theorem physical_sphere {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) :
    A.atlas.Sphere ∧ A.atlas.Pure ∧
      Hull20.Linked (Hull20.relation A.atlas) (Hull20.support (Hull20.relation A.atlas)) ∧
      (∑ i,(A.atlas.nbr i).card)=108 := by
  have cap := cap798 hy hs hu
  have facial := A.all_faces hy hs hu
  have hh : (0:ℝ)≤0.798 := by norm_num
  obtain ⟨s,t⟩ := A.sphere_counts hy hh cap facial (A.lower_degree hy hh cap facial)
  refine ⟨s,A.pure_atlas hy hh cap facial,?_,t⟩
  rw [show Hull20.relation A.atlas=adjacent A.mask from funext fun i => funext (A.atlas_edges i)]
  exact A.connected_graph hy hh cap

private theorem reverse_three (i j k : Label) : ({k,j,i}:Finset Label)={i,j,k} := by
  ext l
  simp only [mem_insert,mem_singleton]
  tauto

theorem physical_faces {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) :
    A.tiles.card=36 ∧ (∀ i,4≤(A.atlas.nbr i).card) := by
  obtain ⟨sphere,hp,_,count⟩ := A.physical_sphere hy hs hu
  have r := sphere.toRegular
  classical
  have same : A.atlas.surface=A.tiles := by
    apply Finset.Subset.antisymm
    · intro s h
      obtain ⟨d,_,rfl⟩ := mem_image.mp h
      have f := A.as_positive hy (by norm_num : (0:ℝ)≤0.798) (cap798 hy hs hu) (A.all_faces hy hs hu) d
      exact A.all_faces hy hs hu (triangle_in_faces A.mask_sym f.1)
    · intro s h
      obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (A.tile_card h)
      have cover := A.all_faces hy hs hu
      have hh : (0:ℝ)≤0.798 := by norm_num
      have cap := cap798 hy hs hu
      rcases A.face_or_reverse hy hh cap cover (A.tile_triangle ij ik jk h) with f|g
      · refine mem_image.mpr ⟨⟨(i,j),f.1.2.2.2.1⟩,mem_univ _,?_⟩
        change ({i,j,A.nextLabel i j}:Finset Label)=_
        rw [A.unique_next (A.positive_exists hy hh cap cover f.1.2.2.2.1) f]
      · refine mem_image.mpr ⟨⟨(k,j),g.1.2.2.2.1⟩,mem_univ _,?_⟩
        change ({k,j,A.nextLabel k j}:Finset Label)=_
        rw [A.unique_next (A.positive_exists hy hh cap cover g.1.2.2.2.1) g]
        exact reverse_three i j k
  have faces := r.face_count hp
  rw [Fintype.card_coe,same] at faces
  rw [Hull20.Atlas.Regular.total_nbr,faces] at count
  exact ⟨by omega,r.degree⟩
#print axioms physical_sphere
#print axioms physical_faces
end
end T20.CaseGeometry.Faceted
