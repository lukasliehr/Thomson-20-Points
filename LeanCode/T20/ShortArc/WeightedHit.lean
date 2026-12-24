import T20.ShortArc.Endpoint
import T20.HullContactHit
namespace T20.CaseGeometry.ArcPath
open GeometryStrongCrossing GeometryStrongReduction ShortArc
open scoped RealInnerProductSpace
noncomputable section

def Envelope (u z x y : V) : Prop :=
  floorSide ⟪u,z⟫ ≤ ⟪u,x⟫ ∧ floorSide ⟪u,z⟫ ≤ ⟪u,y⟫ ∧
  floorSide ⟪u,z⟫ ≤ ⟪z,x⟫ ∧ floorSide ⟪u,z⟫ ≤ ⟪z,y⟫

private theorem balance {a b : ℝ} (ha : 0<a) (hb : 0<b) (s : a+b=1) :
    a-b∈Set.Icc (-1:ℝ) 1 ∧ (1+(a-b))/2=a ∧ (1-(a-b))/2=b :=
  ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem reverse_mix (x y : V) (t : ℝ) : mix y x (-t)=mix x y t := by
  simp only [mix,sub_neg_eq_add,←sub_eq_add_neg]
  rw [add_comm]

private theorem oriented {Y : Config} (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two)
    {u z x y : Label} (uz : u≠z) (xy : x≠y) (ux : u≠x) (uy : u≠y) (zx : z≠x) (zy : z≠y)
    {k s c : ℝ} (hk : 1 ≤ k) (ss : s∈Set.Icc (0:ℝ) 1) (cc : c∈Set.Icc (0:ℝ) 1)
    (eq : mix (Y x) (Y y) c=k • mix (Y u) (Y z) s)
    (strong : product Y u z ∈ Set.Icc (0.435:ℝ) 0.445) (weak : product Y x y<0.425) : Envelope (Y u) (Y z) (Y x) (Y y) := by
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

  have v := ShortArc.endpoint (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) hk ss cc eq weak.le bounds strong
  exact ⟨v true true,v true false,v false true,v false false⟩

private theorem swap_l {u z x y} (e : Envelope z u x y) : Envelope u z x y := by
  unfold Envelope at *
  rw [real_inner_comm z u]
  exact ⟨e.2.2.1,e.2.2.2,e.1,e.2.1⟩

private theorem swap_r {u z x y} (e : Envelope u z y x) : Envelope u z x y :=
  ⟨e.2.1,e.1,e.2.2.2,e.2.2.1⟩

theorem Hit.envelope {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j)
    (hy : admissible Y) (hs : stationary Y) (he : energy Y ≤ 150.881568334)
    (bound : Crossing.ExcludeMarked) (ij : i≠j) (strong : product Y i j ∈ Set.Icc (0.435:ℝ) 0.445) :
    Envelope (Y i) (Y j) (Y p.left) (Y p.right) := by
  let x := p.left
  let y := p.right
  have hk := p.dilates
  have hS := (balance p.apos p.bpos p.left_sum).1
  have hC := (balance p.cpos p.dpos p.right_sum).1
  have eq := p.mix_eq
  have weak := p.weak hy hs he bound ij (by linarith only [strong.1])
  have two := Valence.twoValid
  have pos {x : ℝ} (range : x∈Set.Icc (-1:ℝ) 1) : x∈Set.Icc (0:ℝ) 1 ∨ -x∈Set.Icc (0:ℝ) 1 := by
    rcases le_total 0 x with p|n
    · exact .inl ⟨p,range.2⟩
    · exact .inr ⟨neg_nonneg.mpr n,by linarith only [range.1]⟩
  have s' : product Y j i ∈ Set.Icc (0.435:ℝ) 0.445 := by rw [show product Y j i=product Y i j from real_inner_comm ..];exact strong
  have w' : product Y y x<0.425 := by rw [show product Y y x=product Y x y from real_inner_comm ..];exact weak
  rcases pos hS with a|a <;> rcases pos hC with b|b
  · exact oriented hy hs he two ij p.distinct p.ik p.il p.jk p.jl hk a b eq strong weak
  · exact swap_r (oriented hy hs he two ij p.distinct.symm p.il p.ik p.jl p.jk hk a b
      (by rw [reverse_mix,eq]) strong w')
  · exact swap_l (oriented hy hs he two ij.symm p.distinct p.jk p.jl p.ik p.il hk a b
      (by rw [reverse_mix,eq]) s' weak)
  · exact swap_l (swap_r (oriented hy hs he two ij.symm p.distinct.symm p.jl p.jk p.il p.ik hk a b
      (by rw [reverse_mix,reverse_mix,eq]) s' w'))

#print axioms Hit.envelope
end
end T20.CaseGeometry.ArcPath
