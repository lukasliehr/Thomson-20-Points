import T20.GeometryC12EdgeWeight
import T20.HullOrientedSides
import T20.SepCap

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryC12Weights

theorem side_eq (a b c : V) : CaseGeometry.sideMap a b c = vol a b c := by
  change PhysicalFace.oriented a b c=vol a b c
  unfold PhysicalFace.oriented vol
  ring

theorem tile_slack {Y : Config} (hy : admissible Y) (F : CaseGeometry.Faceted Y)
    (cap : ∀ n : V, ‖n‖=1 → ∃i, 0.798<⟪n,Y i⟫) {i j k : Fin 20} (ht : {i,j,k}∈F.tiles) :
    0≤defect 0.798 ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫*faceWeight ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ := by
  obtain ⟨n,s,hn,hh,hface,hall⟩ := F.tile_plane cap ht
  exact retained_face (hy.2 _) (hy.2 _) (hy.2 _) hn hh.le (hface i (by simp)) (hface j (by simp)) (hface k (by simp))

theorem tile_normal {Y : Config} (F : CaseGeometry.Faceted Y) (cap : ∀n : V, ‖n‖=1 → ∃i,0.798<⟪n,Y i⟫)
    {t} (ht : t∈F.tiles) :
    ∃n : V,(∀i∈t,⟪n,Y i⟫=1) ∧ ∀i,⟪n,Y i⟫≤1 := by
  obtain ⟨n,s,hn,hh,hface,hall⟩ := F.tile_plane cap ht
  have hs : 0<s := by linarith
  refine ⟨s⁻¹ • n,fun i hi => ?_,fun i => ?_⟩
  · rw [real_inner_smul_left,hface _ hi,inv_mul_cancel₀ hs.ne']
  · rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_one hs).mpr (hall i)

theorem edge_slack {Y : Config} (ha : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334)
    (F : CaseGeometry.Faceted Y) (cap : ∀ n : V, ‖n‖=1 → ∃i, 0.798<⟪n,Y i⟫)
    {i j k l : Fin 20} (t1 : {i,j,k}∈F.tiles) (t2 : {i,j,l}∈F.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (il : i≠l) (jl : j≠l) (kl : k≠l) :
    let z := (0.778-⟪Y i,Y j⟫)/(0.778-0.2736)
    let u := chi ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫
    let v := chi ⟪Y i,Y j⟫ ⟪Y i,Y l⟫ ⟪Y j,Y l⟫
    0≤bank0 z*(u+v)+(bank1 z+bank2 z*(1-z))*(edgeF u+edgeF v) := by
  have hsign := F.opposite_sides ha (by norm_num : (0:ℝ)≤0.798) cap t1 t2 ij ik jk il jl kl
  rw [side_eq,side_eq] at hsign
  have upper (a b : Fin 20) (ne : a≠b) : ⟪Y a,Y b⟫<0.778 := Separation.cap0778 ha hs hu _ _ ne
  have sub (a b : Fin 20) (ne : a≠b) : ⟪Y a,Y b⟫<1 := (upper _ _ ne).trans (by norm_num)
  obtain ⟨v,s,hv,sh,hp,_⟩ := F.tile_plane cap t1
  have lower := edge_product_of_support hv (ha.2 i) (ha.2 j) (by norm_num : (0:ℝ)≤0.798)
    (sh.trans_eq (hp i (by simp)).symm) (sh.trans_eq (hp j (by simp)).symm)
  have ht : ⟪Y i,Y j⟫ ∈ Set.Icc (0.2736:ℝ) 0.778 := ⟨by linarith only [lower],(upper _ _ ij).le⟩
  rcases mul_neg_iff.mp hsign with h|h
  · obtain ⟨n,N,H⟩ := tile_normal F cap t1
    exact retained_edge (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _) (N i (by simp)) (N j (by simp))
      (N k (by simp)) (H l) ht h.1 h.2 (sub _ _ ik) (sub _ _ jk) (sub _ _ il) (sub _ _ jl)
  · obtain ⟨n,N,H⟩ := tile_normal F cap t2
    have h' := retained_edge (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _) (N i (by simp)) (N j (by simp))
      (N l (by simp)) (H k) ht h.2 h.1 (sub _ _ il) (sub _ _ jl) (sub _ _ ik) (sub _ _ jk)
    simpa only [add_comm (chi _ ⟪Y i,Y l⟫ _), add_comm (edgeF (chi _ ⟪Y i,Y l⟫ _))] using h'
#print axioms edge_slack
end T20.GeometryC12Weights
