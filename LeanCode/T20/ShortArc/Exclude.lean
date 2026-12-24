import T20.ShortArc.Boundary
open scoped RealInnerProductSpace
namespace T20.ShortArc
open CaseGeometry CaseGeometry.ArcPath
noncomputable section

variable {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y)
    (hu : lowEnergy Y) (bound : Crossing.ExcludeMarked)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < ⟪n,Y i⟫)

include ha hs hu bound cap in
theorem exclude_missing {i j z : Label}
    (iz : i≠z) (jz : j≠z) (absent : ¬ Pair.PackedEdge F.mask i j)
    (none : ¬∃ k, Pair.Shared F.mask i j k) (miss : ¬ Pair.PackedEdge F.mask i z)
    (mode : Regime ⟪Y i,Y j⟫ ⟪Y i,Y z⟫ ⟪Y j,Y z⟫) : False := by
  have high : 0.425 ≤ ⟪Y i,Y z⟫ ∧ 0.425 ≤ ⟪Y j,Y z⟫ := by
    rcases mode with m|m
    · exact m.2
    · exact ⟨le_trans (by norm_num : (0.425:ℝ)≤0.435) m.2.1,
        le_trans (by norm_num : (0.425:ℝ)≤0.435) m.2.2⟩
  obtain ⟨p,l,r⟩ := endpoints F ha hs hu bound iz miss high.1
  obtain ⟨_,xy,_,_,zx,zy⟩ := p.forced ha hs hu bound iz high.1
  have sep := Separation.cap0778 ha hs hu
  have ex : j ≠ p.left := fun e => absent (e.symm ▸ l.1)
  have ey : j ≠ p.right := fun e => absent (e.symm ▸ r.1)
  have noX : ¬ Pair.PackedEdge F.mask j p.left := fun e => none ⟨_,l.1,e⟩
  have noY : ¬ Pair.PackedEdge F.mask j p.right := fun e => none ⟨_,r.1,e⟩
  have lray := boundary_ray F ha hs hu bound cap iz jz ex miss noX l mode zx
  have rray := boundary_ray F ha hs hu bound cap iz jz ey miss noY r mode zy
  have xz : ⟪Y p.left,Y z⟫ ∈ Set.Icc (0.296:ℝ) 0.778 :=
    ⟨(le_trans (by norm_num : (0.296:ℝ)≤0.4901) zx.le).trans_eq (real_inner_comm ..),
      (sep _ _ p.jk.symm).le⟩
  have yz : ⟪Y p.right,Y z⟫ ∈ Set.Icc (0.296:ℝ) 0.778 :=
    ⟨(le_trans (by norm_num : (0.296:ℝ)≤0.4901) zy.le).trans_eq (real_inner_comm ..),
      (sep _ _ p.jl.symm).le⟩
  have bot := le_trans (by norm_num : (0.296:ℝ)≤0.3946) xy.le
  have ind := Common.triangle_ne (ha.2 _) (ha.2 _) (ha.2 _) ⟨bot,(sep _ _ p.distinct).le⟩ xz yz
  have inTest := inside bot ((real_inner_comm ..).trans_le (missing F ha hs hu bound ex noX))
    ((real_inner_comm ..).trans_le (missing F ha hs hu bound ey noY)) xz yz ⟨high.2,(sep j z jz).le⟩
  have kp : 0 < p.k := lt_of_lt_of_le zero_lt_one p.dilates
  apply splitRay (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _) ind inTest lray rray
    p.cpos p.dpos (mul_pos kp p.apos) (g:= -(p.k*p.b))
  rw [p.cross]
  module

#print axioms exclude_missing
end
end T20.ShortArc
