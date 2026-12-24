import T20.Five.Endpoint
namespace T20.Five
open scoped RealInnerProductSpace
open CaseGeometry ArcPath
noncomputable section

def plane (x y : V) (t : ℝ) := mid x y+t • axis x y

theorem plane_sides {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : ⟪x,y⟫∈Set.Icc (0.355:ℝ) 0.445) (t : ℝ) :
    ⟪plane x y t,x⟫=level x y ∧ ⟪plane x y t,y⟫=level x y ∧
    ‖plane x y t‖^2=level x y+t^2 := by
  obtain ⟨nu,a,b,c,d⟩ := frame hx hy h
  have orth : ⟪axis x y,mid x y⟫=0 := by rw [mid,real_inner_smul_right,inner_add_right,a,b];ring
  have sq : ⟪mid x y,mid x y⟫=level x y := by
    conv_lhs => rhs;unfold mid
    rw [real_inner_smul_right,inner_add_right,c,d];ring
  unfold plane
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,sq,
    real_inner_comm (axis x y) (mid x y),orth,real_inner_self_eq_norm_sq (axis x y),nu,a,b,c,d]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

theorem plane_height {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : ⟪x,y⟫∈Set.Icc (0.355:ℝ) 0.445) {t : ℝ} (bound : |t|≤0.24) :
    0<‖plane x y t‖ ∧ 0.79*‖plane x y t‖ < level x y := by
  have e := (plane_sides hx hy h t).2.2
  have lo := (level_range h).1
  have sq : t^2 ≤ 0.24^2 := by nlinarith only [mul_self_le_mul_self (abs_nonneg _) bound,sq_abs t]
  refine ⟨by nlinarith only [e,lo,sq_nonneg t,norm_nonneg (plane x y t)],?_⟩
  apply (sq_lt_sq₀ (by positivity) (by linarith only [lo])).mp
  nlinarith only [e,sq,lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr lo)]

theorem plane_hit {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j)
    (hy : admissible Y) (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445) (t : ℝ) :
    level (Y i) (Y j) ≤ p.c * ⟪plane (Y i) (Y j) t,Y p.left⟫ + p.d * ⟪plane (Y i) (Y j) t,Y p.right⟫ := by
  have a := plane_sides (hy.2 i) (hy.2 j) h t
  rw [←real_inner_smul_right,←real_inner_smul_right,←inner_add_right,p.cross,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,a.1,a.2.1,←add_mul,p.left_sum,one_mul]
  exact le_mul_of_one_le_left (by linarith only [(level_range h).1]) p.dilates

theorem endpoint_pair {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j)
    (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (ij : i≠j) (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445) :
    let g := fun w => ⟪axis (Y i) (Y j),Y w⟫
    let m := fun w => ⟪mid (Y i) (Y j),Y w⟫
    ∀ w, w=p.left ∨ w=p.right → g w≠0 ∧ |level (Y i) (Y j)-m w|≤0.24*|g w| := by
  intro g m w hw
  have H := plane_hit p hy h 0
  simp only [plane,zero_smul,add_zero] at H
  have z := frame (hy.2 i) (hy.2 j) h
  have cross : p.c*g p.left + p.d*g p.right=0 := by
    dsimp [g]
    rw [←real_inner_smul_right,←real_inner_smul_right,←inner_add_right,p.cross,real_inner_smul_right,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,z.2.1,z.2.2.1]
    ring
  have l := endpoint hy hs hu ij p.ik p.jk h
  have r := endpoint hy hs hu ij p.il p.jl h
  rcases hw with rfl|rfl
  · exact reach p.cpos p.dpos p.right_sum H cross l r
  · exact reach p.dpos p.cpos ((add_comm ..).trans p.right_sum)
      (H.trans_eq (add_comm ..)) ((add_comm ..).trans cross) r l
#print axioms endpoint_pair
end
end T20.Five
