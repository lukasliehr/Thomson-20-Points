import T20.HullOppositeChord
import T20.HullSphereVerified
namespace T20.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem Hull.side_ne {Y m} (H : Hull m Y) (hy : admissible Y) {i j k : Label} (t : triangle m i j k) :
    sideMap (Y i) (Y j) (Y k)≠0 := by
  obtain ⟨n,s,hn,hs,on,_⟩ := H.support _ (triangle_in_faces H.symmetric t)
  exact face_orientation_ne hy t.1 t.2.2.1.symm t.2.1 hn (by linarith only [hs])
    (on i (by simp)) (on j (by simp)) (on k (by simp))

theorem Hull.point_boundary {Y m} (H : Hull m Y) {i j k : Label} (t : triangle m i j k) :
    geomCell Y {i,j,k} ⊆ frontier (convexHull ℝ (Set.range Y)) := by
  rw [H.boundary]
  exact Set.subset_iUnion_of_subset _ (Set.subset_iUnion_of_subset (triangle_in_faces H.symmetric t) Set.Subset.rfl)

theorem Hull.sides_opposed {Y m} (H : Hull m Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) {i j k l : Label} (t1 : triangle m i j k)
    (t2 : triangle m i j l) (kl : k≠l) :
    sideMap (Y i) (Y j) (Y k) * sideMap (Y i) (Y j) (Y l)<0 := by
  let a := Y i; let b := Y j; let c := Y k; let d := Y l
  let sc := sideMap a b c; let sd := sideMap a b d
  have nc : sc≠0 := H.side_ne hy t1
  have nd : sd≠0 := H.side_ne hy t2
  by_contra! same
  have prod : 0<sc*sd := lt_of_le_of_ne same (Ne.symm (mul_ne_zero nc nd))
  let u := sideMap d b c/sc; let v := sideMap a d c/sc; let w := sd/sc
  have wp : 0<w := by
    rcases mul_pos_iff.mp prod with ⟨p,q⟩|⟨p,q⟩
    · exact div_pos q p
    · exact div_pos_of_neg_of_neg q p
  let z := 1+|u|+|v|
  have uz : 0<z+u := by dsimp [z];linarith only [neg_abs_le u,abs_nonneg v]
  have vz : 0<z+v := by dsimp [z];linarith only [neg_abs_le v,abs_nonneg u]
  have zp : 0<z := by dsimp [z];positivity
  let p := z • a+z • b+d
  have e : p=(z+u) • a+(z+v) • b+w • c := by
    have eq : d=u • a+v • b+w • c := basis_expand _ _ _ _ nc
    dsimp only [p];rw [eq,add_smul z u,add_smul z v];abel
  have s1 := add_pos (add_pos uz vz) wp
  have s2 := add_pos (add_pos zp zp) (by norm_num : (0:ℝ)<1)
  have p1 : (z+u+(z+v)+w)⁻¹ • p∈geomCell Y {i,j,k} :=
    e.symm ▸ normalized_triple Y i j k uz.le vz.le wp.le s1
  have p2 : (z+z+1)⁻¹ • p∈geomCell Y {i,j,l} := by
    simpa only [one_smul] using! normalized_triple Y i j l zp.le zp.le (by norm_num : (0:ℝ)≤1) s2
  have eq := boundary_same_ray hy (by norm_num : (0:ℝ)≤0.798) (Faceted.cap798 hy hs hu)
    (inv_pos.mpr s1) (inv_pos.mpr s2) p (H.point_boundary t1 p1) (H.point_boundary t2 p2)
  have both : (z+z+1)⁻¹ • p∈geomCell Y {i,j,k} ∩ geomCell Y {i,j,l} := ⟨eq ▸ p1,p2⟩
  rw [H.intersections _ (triangle_in_faces H.symmetric t1) _ (triangle_in_faces H.symmetric t2)] at both
  have sub : ({i,j,k}:Finset Label) ∩ {i,j,l} ⊆ {i,j} := by intro x hx;simp at hx ⊢;grind
  have zero := span_pair_side Y i j (cell_mono Y sub both)
  change sideMap a b ((z+z+1)⁻¹ • (z • a+z • b+d))=0 at zero
  simp only [map_smul,map_add,side_first,side_second,smul_zero,zero_add,smul_eq_mul,mul_zero] at zero
  exact (mul_ne_zero (inv_ne_zero s2.ne') nd) zero

theorem Hull.weak_sides {Y m} (H : Hull m Y) {i j k : Label} (t : triangle m i j k)
    (weak : product Y i j<0.425) : 0.425≤product Y i k ∧ 0.425≤product Y j k := by
  obtain ⟨ij,jk,ki,e,f,g⟩ := t
  have rev : triangle m j i k :=
    ⟨ij.symm,ki.symm,jk.symm,(H.symmetric ..).trans e,(H.symmetric ..).trans g,(H.symmetric ..).trans f⟩
  have w : product Y j i<0.425 := by rw [show product Y j i=product Y i j from real_inner_comm ..];exact weak
  exact ⟨le_of_not_gt (fun bad => H.atMostOneWeak i j k ⟨ij,jk,ki,e,f,g⟩ ⟨weak,bad⟩),
    le_of_not_gt (fun bad => H.atMostOneWeak j i k rev ⟨w,bad⟩)⟩

open GeometryStrongReduction in
theorem Hull.diagonal {Y m} (H : Hull m Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) {i j k l : Label} (t1 : triangle m i j k)
    (t2 : triangle m i j l) (kl : k≠l) (weak : product Y i j<0.425) :
    ∃ (s t c : ℝ),1 ≤ s ∧ t∈Set.Icc (-1:ℝ) 1 ∧ c∈Set.Icc (-1:ℝ) 1 ∧
      mix (Y i) (Y j) c=s • mix (Y k) (Y l) t := by
  obtain ⟨n,d,hn,hgt,on,bound⟩ := H.support _ (triangle_in_faces H.symmetric t1)
  have ni := on i (by simp)
  have nj := on j (by simp)
  have p := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ)≤0.805)
    (hgt.trans_eq ni.symm) (hgt.trans_eq nj.symm)
  exact opposite_chord (hy.2 _) (hy.2 _) (hy.2 _) (hy.2 _) (H.sides_opposed hy hs hu t1 t2 kl)
    (by linarith only [p]) weak (H.weak_sides t1 weak).1 (H.weak_sides t2 weak).1
    (H.weak_sides t1 weak).2 (H.weak_sides t2 weak).2 (by linarith only [hgt]) ni nj (on k (by simp)) (bound l)
#print axioms Hull.diagonal
end
end T20.CaseGeometry
