import T20.GeometryMissingEdge
import T20.GeometryOuterCrossLocal
import T20.GeometryPoleTwoResult
import T20.HullForcedSides
import T20.HullCanonicalMesh
namespace T20.CaseGeometry.ArcPath
open GeometryDiagonal GeometryStrongCrossing GeometryStrongReduction
open scoped RealInnerProductSpace
noncomputable section

private theorem offset {a b : ℝ} (ha : 0<a) (hb : 0<b) (s : a+b=1) :
    a-b∈Set.Icc (-1:ℝ) 1 ∧ (1+(a-b))/2=a ∧ (1-(a-b))/2=b :=
  ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem Hit.mix_eq {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j) :
    mix (Y p.left) (Y p.right) (p.c-p.d) = p.k • mix (Y i) (Y j) (p.a-p.b) := by
  obtain ⟨_,a,b⟩ := offset p.apos p.bpos p.left_sum
  obtain ⟨_,c,d⟩ := offset p.cpos p.dpos p.right_sum
  rw [mix,mix,c,d,a,b]
  exact p.cross

theorem Hit.weak {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j)
    (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 150.881568334)
    (bound : Crossing.ExcludeMarked) (ij : i≠j) (strong : 0.425 ≤ product Y i j) :
    product Y p.left p.right < 0.425 := by
  have hc : Crossing.Separated Y := fun i j ne => (Separation.cap0778 hy hs hu i j ne).le
  have chord : crossAt (Y i) (Y j) (Y p.left) (Y p.right) (p.a-p.b) (p.c-p.d) := by
    change ‖mix _ _ _‖ • mix _ _ _ = ‖mix _ _ _‖ • mix _ _ _
    rw [p.mix_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [p.dilates] : 0≤p.k),
        smul_smul,mul_comm]
  by_contra! high
  apply (not_lt.mpr hu)
  apply bound Y hy hs hc i j p.left p.right ij p.distinct p.ik p.il p.jk p.jl
  exact geometry chord (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _)
    (abs_le.mpr (offset p.apos p.bpos p.left_sum).1) (abs_le.mpr (offset p.cpos p.dpos p.right_sum).1)
    ⟨strong,(hc i j ij).trans (by norm_num)⟩ ⟨high,(hc _ _ p.distinct).trans (by norm_num)⟩
    (hc _ _ p.ik) (hc _ _ p.il) (hc _ _ p.jk) (hc _ _ p.jl)

def CrossBound (u z x y : V) := ⟪u,z⟫<0.445 ∧ Enforced u z x y
private theorem reverse_mix (x y : V) (t : ℝ) : mix y x (-t)=mix x y t := by
  simp only [mix,sub_neg_eq_add,←sub_eq_add_neg]
  rw [add_comm]

private theorem oriented {Y : Config} (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two)
    {u z x y : Label} (uz : u≠z) (xy : x≠y) (ux : u≠x) (uy : u≠y) (zx : z≠x) (zy : z≠y)
    {k s c : ℝ} (hk : 1 ≤ k) (ss : s∈Set.Icc (0:ℝ) 1) (cc : c∈Set.Icc (0:ℝ) 1)
    (eq : mix (Y x) (Y y) c=k • mix (Y u) (Y z) s)
    (strong : 0.425 ≤ product Y u z) (weak : product Y x y<0.425) : CrossBound (Y u) (Y z) (Y x) (Y y) := by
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
  refine ⟨missing_contact_product (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) hk ss cc eq weak.le (cap u x ux).le (swap ux zx uz),?_⟩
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


private theorem swap_left {u z x y} (e : CrossBound z u x y) : CrossBound u z x y :=
  ⟨by rw [real_inner_comm z u]; exact e.1,e.2.1,e.2.2.2.2.1,e.2.2.2.2.2,e.2.2.1,e.2.2.2.1⟩
private theorem swap_right {u z x y} (e : CrossBound u z y x) : CrossBound u z x y :=
  ⟨e.1,by rw [real_inner_comm y x];exact e.2.1,e.2.2.2.1,e.2.2.1,e.2.2.2.2.2,e.2.2.2.2.1⟩

theorem Hit.forced {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j)
    (hy : admissible Y) (hs : stationary Y) (he : energy Y ≤ 150.881568334)
    (bound : Crossing.ExcludeMarked) (ij : i≠j) (strong : 0.425 ≤ product Y i j) :
    CrossBound (Y i) (Y j) (Y p.left) (Y p.right) := by
  let x := p.left
  let y := p.right
  have hk := p.dilates
  have hS := (offset p.apos p.bpos p.left_sum).1
  have hC := (offset p.cpos p.dpos p.right_sum).1
  have eq := p.mix_eq
  have weak := p.weak hy hs he bound ij strong
  have two := Valence.twoValid
  have pos {x : ℝ} (range : x∈Set.Icc (-1:ℝ) 1) : x∈Set.Icc (0:ℝ) 1 ∨ -x∈Set.Icc (0:ℝ) 1 := by
    rcases le_total 0 x with p|n
    · exact .inl ⟨p,range.2⟩
    · exact .inr ⟨neg_nonneg.mpr n,by linarith only [range.1]⟩
  have s' : 0.425 ≤ product Y j i := by rw [show product Y j i=product Y i j from real_inner_comm ..];exact strong
  have w' : product Y y x<0.425 := by rw [show product Y y x=product Y x y from real_inner_comm ..];exact weak
  rcases pos hS with a|a <;> rcases pos hC with b|b
  · exact oriented hy hs he two ij p.distinct p.ik p.il p.jk p.jl hk a b eq strong weak
  · exact swap_right (oriented hy hs he two ij p.distinct.symm p.il p.ik p.jl p.jk hk a b
      (by rw [reverse_mix,eq]) strong w')
  · exact swap_left (oriented hy hs he two ij.symm p.distinct p.jk p.jl p.ik p.il hk a b
      (by rw [reverse_mix,eq]) s' weak)
  · exact swap_left (swap_right (oriented hy hs he two ij.symm p.distinct.symm p.jl p.jk p.il p.ik hk a b
      (by rw [reverse_mix,reverse_mix,eq]) s' w'))

#print axioms Hit.forced
end
end T20.CaseGeometry.ArcPath
