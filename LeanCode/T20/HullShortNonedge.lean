import T20.HullRealization
import T20.HullOppositeChord
import T20.GeometryPoleTwoBound
namespace T20.CaseGeometry
open GeometryStrongReduction
open scoped RealInnerProductSpace
noncomputable section
theorem OrientedHull.weak_sides {Y m} (H : OrientedHull m Y) {i j k : Label} (t : triangle m i j k)
    (weak : product Y i j<0.425) : 0.425≤product Y i k ∧ 0.425≤product Y j k := by
  obtain ⟨ij,jk,ki,e,f,g⟩ := t
  have rev : triangle m j i k :=
    ⟨ij.symm,ki.symm,jk.symm,(H.symmetric ..).trans e,(H.symmetric ..).trans g,(H.symmetric ..).trans f⟩
  have w : product Y j i<0.425 := by rw [show product Y j i=product Y i j from real_inner_comm ..];exact weak
  exact ⟨le_of_not_gt (fun bad => H.atMostOneWeak i j k ⟨ij,jk,ki,e,f,g⟩ ⟨weak,bad⟩),
    le_of_not_gt (fun bad => H.atMostOneWeak j i k rev ⟨w,bad⟩)⟩

open GeometryStrongReduction in
theorem OrientedHull.crossing {Y m} (H : OrientedHull m Y) (hy : admissible Y) {i j k l : Label} (t1 : triangle m i j k)
    (t2 : triangle m i j l) (kl : k≠l) (weak : product Y i j<0.425) :
    ∃ (s t c : ℝ),1 ≤ s ∧ t∈Set.Icc (-1:ℝ) 1 ∧ c∈Set.Icc (-1:ℝ) 1 ∧
      mix (Y i) (Y j) c=s • mix (Y k) (Y l) t := by
  obtain ⟨n,d,hn,hgt,on,bound⟩ := H.support _ (triangle_in_faces H.symmetric t1)
  have ni := on i (by simp)
  have nj := on j (by simp)
  have p := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ)≤0.805)
    (hgt.trans_eq ni.symm) (hgt.trans_eq nj.symm)
  exact opposite_chord (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) (H.orientation _ _ _ _ kl t1 t2)
    (by linarith only [p]) weak (H.weak_sides t1 weak).1 (H.weak_sides t2 weak).1
    (H.weak_sides t1 weak).2 (H.weak_sides t2 weak).2 (by linarith only [hgt]) ni nj (on k (by simp)) (bound l)
private theorem reverse_mix (x y : V) (t : ℝ) : mix y x (-t)=mix x y t := by
  simp only [mix,sub_neg_eq_add,←sub_eq_add_neg]
  rw [add_comm]

private theorem ceiling {Y : Config} (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two)
    {u z x y : Label} (uz : u≠z) (xy : x≠y) (ux : u≠x) (uy : u≠y) (zx : z≠x) (zy : z≠y)
    {k s c : ℝ} (hk : 1 ≤ k) (ss : s∈Set.Icc (0:ℝ) 1) (cc : c∈Set.Icc (0:ℝ) 1)
    (eq : mix (Y x) (Y y) c=k • mix (Y u) (Y z) s)
    (weak : product Y x y<0.425) : product Y u z < 0.445 := by
  have cap := Separation.cap0778 hy hs he
  have mean {p j l : Label} (pj : p≠j) (pl : p≠l) (jl : j≠l) :
      (⟪Y p,Y j⟫+⟪Y p,Y l⟫)/2≤0.765 := (Valence.twoSpokes_le_of_valid two hy hs he pj pl jl).le
  have swap {p j l : Label} (pj : j≠p) (pl : l≠p) (jl : j≠l) :
      (⟪Y j,Y p⟫+⟪Y l,Y p⟫)/2≤0.765 := by
    rw [real_inner_comm (Y p) (Y j),real_inner_comm (Y p) (Y l)]
    exact mean pj.symm pl.symm jl
  exact missing_contact_product (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) hk ss cc eq weak.le
    (cap u x ux).le (swap ux zx uz)

/-- This estimate uses only the oriented mesh, before any distance bounds are installed. -/
theorem OrientedHull.short_nonedge {Y m} (H : OrientedHull m Y) (hy : admissible Y) (hs : stationary Y)
    (he : energy Y≤150.881568334) (two : Valence.twoMark.Valid Valence.two)
    (i j : Label) (ij : i≠j) (miss : ¬ Pair.PackedEdge m i j) : product Y i j ≤ 89/200 := by
  by_cases strong : 0.425 < product Y i j
  · have absent : adjacent m i j=false := Bool.eq_false_iff.mpr miss
    obtain ⟨x,y,t,v,weak⟩ := H.nonedgeHigh i j ij absent strong
    suffices product Y i j < 0.445 by linarith only [this]
    obtain ⟨k,s,c,hk,hS,hC,eq⟩ := H.crossing hy t v ij weak
    have pos {x : ℝ} (range : x∈Set.Icc (-1:ℝ) 1) : x∈Set.Icc (0:ℝ) 1 ∨ -x∈Set.Icc (0:ℝ) 1 := by
      rcases le_total 0 x with p|n
      · exact .inl ⟨p,range.2⟩
      · exact .inr ⟨neg_nonneg.mpr n,by linarith only [range.1]⟩
    have w' : product Y y x<0.425 := by rw [show product Y y x=product Y x y from real_inner_comm ..];exact weak
    rcases pos hS with a|a <;> rcases pos hC with b|b
    · exact ceiling hy hs he two ij t.1 t.2.2.1 t.2.1.symm v.2.2.1 v.2.1.symm hk a b eq weak
    · exact ceiling hy hs he two ij t.1.symm t.2.1.symm t.2.2.1 v.2.1.symm v.2.2.1 hk a b
        (by rw [reverse_mix,eq]) w'
    · rw [show product Y i j=product Y j i from real_inner_comm ..]
      exact ceiling hy hs he two ij.symm t.1 v.2.2.1 v.2.1.symm t.2.2.1 t.2.1.symm hk a b
        (by rw [reverse_mix,eq]) weak
    · rw [show product Y i j=product Y j i from real_inner_comm ..]
      exact ceiling hy hs he two ij.symm t.1.symm v.2.1.symm v.2.2.1 t.2.1.symm t.2.2.1 hk a b
        (by rw [reverse_mix,reverse_mix,eq]) w'
  · linarith only [strong]
#print axioms OrientedHull.short_nonedge
end
end T20.CaseGeometry
