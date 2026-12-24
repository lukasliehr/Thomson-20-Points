import T20.HullPhysicalDiagonal
import T20.GeometryPoleTwoBound
namespace T20.CaseGeometry
open GeometryStrongCrossing GeometryStrongReduction
open scoped RealInnerProductSpace
noncomputable section

private theorem reverse_mix (x y : V) (t : ℝ) : mix y x (-t)=mix x y t := by
  simp only [mix,sub_neg_eq_add,←sub_eq_add_neg]
  rw [add_comm]

def Enforced (u z x y : V) : Prop := 0.3946<⟪x,y⟫ ∧
  0.4901<⟪u,x⟫ ∧ 0.4901<⟪u,y⟫ ∧ 0.4901<⟪z,x⟫ ∧ 0.4901<⟪z,y⟫

private theorem oriented {Y : Config} (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two)
    {u z x y : Label} (uz : u≠z) (xy : x≠y) (ux : u≠x) (uy : u≠y) (zx : z≠x) (zy : z≠y)
    {k s c : ℝ} (hk : 1 ≤ k) (ss : s∈Set.Icc (0:ℝ) 1) (cc : c∈Set.Icc (0:ℝ) 1)
    (eq : mix (Y x) (Y y) c=k • mix (Y u) (Y z) s)
    (strong : 0.425 < product Y u z) (weak : product Y x y<0.425) : Enforced (Y u) (Y z) (Y x) (Y y) := by
  have cap := Separation.cap0778 hy hs he
  have mean {p j l : Label} (pj : p≠j) (pl : p≠l) (jl : j≠l) :
      (⟪Y p,Y j⟫+⟪Y p,Y l⟫)/2≤0.765 := (Valence.twoSpokes_le_of_valid two hy hs he pj pl jl).le
  have swap {p j l : Label} (pj : j≠p) (pl : l≠p) (jl : j≠l) :
      (⟪Y j,Y p⟫+⟪Y l,Y p⟫)/2≤0.765 := by
    rw [real_inner_comm (Y p) (Y j),real_inner_comm (Y p) (Y l)]
    exact mean pj.symm pl.symm jl
  have bounds : SideCaps (Y u) (Y z) (Y x) (Y y) := by
    constructor
    · intro a b;cases a <;> cases b <;> first | exact (cap _ _ ux).le | exact (cap _ _ uy).le | exact (cap _ _ zx).le | exact (cap _ _ zy).le
    · intro b;cases b
      · exact swap uy zy uz
      · exact swap ux zx uz
    · intro a;cases a
      · exact mean zx zy xy
      · exact mean ux uy xy
  have row : (GeometryStrongCrossing.p 0:ℝ)≤(1+⟪Y u,Y z⟫)/2 := by
    norm_num [GeometryStrongCrossing.p,GeometryStrongCrossing.row]
    unfold product at strong
    linarith only [strong]
  have v := sides 0 (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) hk ss cc eq weak.le bounds row
  have w := crossed 0 (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) hk ss cc eq weak.le bounds row
  norm_num [GeometryStrongCrossing.row] at w
  refine ⟨by linarith only [w],?_,?_,?_,?_⟩
  · have a := v true true; norm_num [GeometryStrongCrossing.row,point] at a;linarith only [a]
  · have a := v true false; norm_num [GeometryStrongCrossing.row,point] at a;linarith only [a]
  · have a := v false true; norm_num [GeometryStrongCrossing.row,point] at a;linarith only [a]
  · have a := v false false; norm_num [GeometryStrongCrossing.row,point] at a;linarith only [a]

private theorem swap_left {u z x y} (e : Enforced z u x y) : Enforced u z x y :=
  ⟨e.1,e.2.2.2.1,e.2.2.2.2,e.2.1,e.2.2.1⟩
private theorem swap_right {u z x y} (e : Enforced u z y x) : Enforced u z x y :=
  ⟨by rw [real_inner_comm y x];exact e.1,e.2.2.1,e.2.1,e.2.2.2.2,e.2.2.2.1⟩

theorem Hull.enforced {Y m} (H : Hull m Y) (hy : admissible Y) (hs : stationary Y)
    (he : energy Y≤150.881568334) (two : Valence.twoMark.Valid Valence.two)
    {i j x y : Label} (t : triangle m x y i) (v : triangle m x y j) (ij : i≠j)
    (strong : 0.425 < product Y i j) (weak : product Y x y<0.425) :
    Enforced (Y i) (Y j) (Y x) (Y y) := by
  obtain ⟨k,s,c,hk,hS,hC,eq⟩ := H.diagonal hy hs he t v ij weak
  have pos {x : ℝ} (range : x∈Set.Icc (-1:ℝ) 1) : x∈Set.Icc (0:ℝ) 1 ∨ -x∈Set.Icc (0:ℝ) 1 := by
    rcases le_total 0 x with p|n
    · exact .inl ⟨p,range.2⟩
    · exact .inr ⟨neg_nonneg.mpr n,by linarith only [range.1]⟩
  have s' : 0.425 < product Y j i := by rw [show product Y j i=product Y i j from real_inner_comm ..];exact strong
  have w' : product Y y x<0.425 := by rw [show product Y y x=product Y x y from real_inner_comm ..];exact weak
  rcases pos hS with a|a <;> rcases pos hC with b|b
  · exact oriented hy hs he two ij t.1 t.2.2.1 t.2.1.symm v.2.2.1 v.2.1.symm hk a b eq strong weak
  · exact swap_right (oriented hy hs he two ij t.1.symm t.2.1.symm t.2.2.1 v.2.1.symm v.2.2.1 hk a b
      (by rw [reverse_mix,eq]) strong w')
  · exact swap_left (oriented hy hs he two ij.symm t.1 v.2.2.1 v.2.1.symm t.2.2.1 t.2.1.symm hk a b
      (by rw [reverse_mix,eq]) s' weak)
  · exact swap_left (swap_right (oriented hy hs he two ij.symm t.1.symm v.2.1.symm v.2.2.1 t.2.1.symm t.2.2.1 hk a b
      (by rw [reverse_mix,reverse_mix,eq]) s' w'))
#print axioms Hull.enforced
end
end T20.CaseGeometry
