import T20.HullContactHit
namespace T20.CaseGeometry
open ArcPath
open scoped RealInnerProductSpace
noncomputable section

def WeakMatching {Y} (F : Faceted Y) :=
  ∀ i j k, triangle F.mask i j k → ¬(product Y i j < 0.425 ∧ product Y i k < 0.425)

/-- A crossed edge supplies both triangles directly. A second missing side would
itself have to respect the smaller ceiling for missing contacts. -/
theorem Faceted.incidence_of_crossing {Y : Config} (F : Faceted Y)
    (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (bound : Crossing.ExcludeMarked) (matching : WeakMatching F) : MeshEstimates F := by
  have cap := Faceted.cap798 hy hs he
  have sep := Separation.cap0778 hy hs he
  have hit {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false) (high : 0.425≤product Y i j) :
      Nonempty (Hit Y F i j) :=
    hit_of_missing F hy (fun a b h => (sep a b h).le) (by norm_num : (0:ℝ)≤0.798) cap ij miss high
  have side {i j : Label} (ij : i≠j) (high : 0.4901<⟪Y i,Y j⟫) : adjacent F.mask i j=true := by
    by_contra bad
    have hi : 0.425≤product Y i j := le_of_lt (lt_trans (by norm_num : (0.425:ℝ)<0.4901) high)
    obtain ⟨p⟩ := hit ij (Bool.eq_false_iff.mpr bad) hi
    linarith only [(p.forced hy hs he bound ij hi).1,high]
  refine ⟨?_,matching⟩
  intro i j ij miss high
  have high := high.le
  obtain ⟨p⟩ := hit ij miss high
  obtain ⟨_,_,ix,iy,jx,jy⟩ := p.forced hy hs he bound ij high
  exact ⟨p.left,p.right,
    ⟨p.distinct,p.il.symm,p.ik,p.adjacent_edge,(F.mask_sym ..).trans (side p.il iy),side p.ik ix⟩,
    ⟨p.distinct,p.jl.symm,p.jk,p.adjacent_edge,(F.mask_sym ..).trans (side p.jl jy),side p.jk jx⟩,
    p.weak hy hs he bound ij high⟩
#print axioms Faceted.incidence_of_crossing
end
end T20.CaseGeometry
