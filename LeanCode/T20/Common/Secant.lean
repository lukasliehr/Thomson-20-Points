import T20.GeometryStarAngles
namespace T20.Common
open Real Finset GeometrySupportAngle
noncomputable section

/-- A line below the support-angle cosine for the strengthened .805 cover. -/
def line (x : ℝ) := 0.479 + 1.1*(0.778-x)
def floorC (x : ℝ) := cosineFloor 0.805 x
def alpha (x : ℝ) := arccos (floorC x)

theorem line_floor {x : ℝ} (h : x∈Set.Icc (0.66:ℝ) 0.778) : line x≤floorC x := by
  rw [floorC,cosineFloor,if_neg (by linarith only [h.1] : ¬x≤(0.805:ℝ)^2)]
  apply le_sqrt_of_sq_le
  apply (le_div_iff₀ (show 0<(1-0.805^2)*(1+x) by linarith only [h.1])).mpr
  unfold line
  let t := 0.778-x
  have lo : 0≤t := sub_nonneg.mpr h.2
  have hi : t≤0.118 := by unfold t; linarith only [h.1]
  have pos := mul_nonneg lo (sub_nonneg.mpr hi)
  have cube := pow_nonneg lo 3
  dsimp [t] at lo pos cube
  linarith only [lo,pos,cube]

theorem low_floor {x : ℝ} (h : x∈Set.Icc (0:ℝ) 0.66) : line 0.66 ≤ floorC x := by
  unfold floorC cosineFloor line
  split_ifs with p
  · have q := mul_self_le_mul_self h.1 p
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (show 0<1-x^2 by nlinarith only [q])).mpr
    nlinarith only [q]
  · apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (show 0<(1-0.805^2)*(1+x) by linarith only [h.1])).mpr
    linarith only [h.2]

theorem floor_range {u : ℝ} (h : u∈Set.Icc (0:ℝ) 0.778) :
    0.479 ≤ floorC u ∧ floorC u ≤ 1 := by
  constructor
  · by_cases hl : u≤0.66
    · exact le_trans (by norm_num [line]) (low_floor ⟨h.1,hl⟩)
    · exact le_trans (by dsimp [line];linarith only [h.2]) (line_floor ⟨le_of_not_ge hl,h.2⟩)
  · rw [floorC,cosineFloor]
    split_ifs with p
    · apply sqrt_le_iff.mpr
      have l : 0<1-u^2 := by nlinarith only [mul_self_le_mul_self h.1 h.2]
      exact ⟨zero_le_one,(div_le_iff₀ l).mpr (by linarith only)⟩
    · apply sqrt_le_iff.mpr
      exact ⟨zero_le_one,(div_le_iff₀ (show 0<(1-0.805^2)*(1+u) by linarith only [h.1])).mpr
        (by linarith only [le_of_not_ge p])⟩

theorem avg_lower {p q r : ℝ} (hp : p∈Set.Icc (0:ℝ) 0.778)
    (hq : q∈Set.Icc (0:ℝ) 0.778) (hr : r∈Set.Icc (0:ℝ) 0.778) :
    floorC p + floorC q + 2*floorC r ≤ 4*cos ((alpha p+alpha q+2*alpha r)/4) := by
  let t := ![p,q,r,r]
  have mem (i : Fin 4) : t i∈Set.Icc (0:ℝ) 0.778 := by
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
    · exact hr
  have hb (i : Fin 4) : alpha (t i)∈Set.Icc (-(π/2)) (π/2) := by
    exact ⟨by unfold alpha; linarith only [pi_pos,arccos_nonneg (floorC (t i))],
      arccos_le_pi_div_two.mpr (by linarith only [(floor_range (mem i)).1])⟩
  have hv (i : Fin 4) : cos (alpha (t i))=floorC (t i) :=
    cos_arccos (by linarith only [(floor_range (mem i)).1]) (floor_range (mem i)).2
  have h := strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=univ) (w:=fun _:Fin 4 => (1/4:ℝ))
    (fun _ _ => by norm_num) (by norm_num) (fun i _ => hb i)
  simp only [smul_eq_mul,hv,←mul_sum,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  change 1/4*(floorC p+(floorC q+(floorC r+floorC r))) ≤
    cos (1/4*(alpha p+(alpha q+(alpha r+alpha r)))) at h
  rw [show 1/4*(alpha p+(alpha q+(alpha r+alpha r)))=(alpha p+alpha q+2*alpha r)/4 by ring] at h
  linarith only [h]

#print axioms avg_lower
end
end T20.Common
