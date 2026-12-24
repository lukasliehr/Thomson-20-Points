import T20.GeometryStarAngles
import T20.HullBoundaryTiles
import T20.SepCap

open scoped RealInnerProductSpace
open InnerProductGeometry Real Finset
noncomputable section
namespace T20.GeometrySupportAngle

structure Supported (z u v : V) : Prop where
  plane : ∃ (n : V) (s : ℝ), ‖n‖=1 ∧ 0.798<s ∧ ⟪n,u⟫=s ∧ ⟪n,v⟫=s ∧ ⟪n,z⟫≤s

theorem cycle_mean (A : Fin 3 → V) (z : V) (hA : ∀i,‖A i‖=1) (hz : ‖z‖=1)
    (hs : ∀i j,i≠j → Supported z (A i) (A j)) (hb : ∀i,⟪z,A i⟫≤0.778)
    (w : Fin 3→ℝ) (hw : ∀i,0<w i) {k : ℝ} (hk : 0<k) (he : (∑ i,w i • A i)=k • z) :
    2.247 < ∑ i,⟪z,A i⟫ := by
  let p i := ⟪z,A i⟫
  have hpos (i j : Fin 3) : 0<⟪A i,A j⟫ := by
    by_cases same : i=j
    · simp [same,hA]
    · obtain ⟨n,s,hn,hh,h₁,h₂,_⟩ := (hs i j same).plane
      have h := T20.edge_product_of_support hn (hA i) (hA j) (by norm_num : (0:ℝ)≤0.798) (hh.trans_eq h₁.symm) (hh.trans_eq h₂.symm)
      linarith only [h]
  have hp (i : Fin 3) : 0<p i := by
    have e := congrArg (fun v : V=>⟪v,A i⟫) he
    simp only [sum_inner,real_inner_smul_left] at e
    exact pos_of_mul_pos_right ((sum_pos (s:=univ) (fun j _ => mul_pos (hw j) (hpos j i)) univ_nonempty).trans_eq e) hk.le
  have hdot := congrArg (fun v : V => ⟪z,v⟫) he
  simp only [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,hz,one_pow,mul_one] at hdot
  have proj : (∑ i,w i • tangent z (A i))=0 := by
    calc
      _ = (∑ i,w i • A i) - (∑ i,w i*⟪z,A i⟫) • z := by simp only [tangent,smul_sub,Finset.sum_sub_distrib,sum_smul,mul_smul]
      _ = _ := by rw [he,hdot,sub_self]
  rw [Fin.sum_univ_three] at proj
  have hn (i : Fin 3) : tangent z (A i)≠0 := tangent_ne hz (hA i)
    (by rw [abs_of_pos (hp i)]; linarith only [hb i])
  have hcircle := surrounds (hw 0).le (hw 1).le (hw 2) (hn 2) proj
  let α i := arccos (cosineFloor 0.798 (p i))
  have upper (i j : Fin 3) (h : i≠j) : angle (tangent z (A i)) (tangent z (A j)) ≤ α i+α j := by
    obtain ⟨n,s,hn,hh,h₁,h₂,hz'⟩ := (hs i j h).plane
    have hs' (i : Fin 3) : ⟪z,A i⟫∈Set.Ico (0:ℝ) 0.798 := ⟨(hp i).le,by linarith only [hb i]⟩
    have a := support_upper hz (hA i) hn (by norm_num : (0.798:ℝ)∈Set.Ioo 0 1) (hs' i) hh.le h₁ hz'
    have b := support_upper hz (hA j) hn (by norm_num : (0.798:ℝ)∈Set.Ioo 0 1) (hs' j) hh.le h₂ hz'
    rw [angle_comm] at b
    exact (angle_le_angle_add_angle _ (tangent z n) _).trans (add_le_add a b)
  apply star_threshold p (fun i => ⟨(hp i).le,hb i⟩)
  change π≤∑ i,α i
  rw [Fin.sum_univ_three]
  linarith only [hcircle,upper 0 1 (by decide),upper 1 2 (by decide),upper 2 0 (by decide)]

theorem no_label_in_cycle_le {Y : Config} (hy : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334) (F : CaseGeometry.Faceted Y)
    (cap : ∀ n : V, ‖n‖=1 → ∃i,0.798<⟪n,Y i⟫)
    (f : Fin 3→Fin 20) (inj : Function.Injective f)
    (edges : ∀ i j,i≠j → ∃ t∈F.tiles, f i∈t ∧ f j∈t)
    {l : Fin 20} (hl : ∀ i,l≠f i) (hstar : (∑ i,⟪Y l,Y (f i)⟫) ≤ 2.247)
    (w : Fin 3→ℝ) (hw : ∀i,0<w i) {k : ℝ} (hk : 0<k) :
    (∑ i,w i • Y (f i)) ≠ k • Y l := by
  intro he
  refine (not_lt_of_ge hstar) (cycle_mean (Y∘f) (Y l) (fun i=>hy.2 _) (hy.2 _) ?_
    (fun i=>(Separation.cap0778 hy hs hu _ _ (hl i)).le) w hw hk he)
  intro i j h
  obtain ⟨t,ht,hi,hj⟩ := edges i j h
  obtain ⟨n,s,nn,hh,side,major⟩ := F.tile_plane cap ht
  exact ⟨n,s,nn,hh,side _ hi,side _ hj,major _⟩
theorem no_label_in_cycle {Y : Config} (hy : minimizes Y) (F : CaseGeometry.Faceted Y)
    (cap : ∀ n : V, ‖n‖=1 → ∃i,0.798<⟪n,Y i⟫)
    (f : Fin 3→Fin 20) (inj : Function.Injective f)
    (edges : ∀ i j,i≠j → ∃ t∈F.tiles, f i∈t ∧ f j∈t)
    {l : Fin 20} (hl : ∀ i,l≠f i) (hstar : (∑ i,⟪Y l,Y (f i)⟫) ≤ 2.247)
    (w : Fin 3→ℝ) (hw : ∀i,0<w i) {k : ℝ} (hk : 0<k) :
    (∑ i,w i • Y (f i)) ≠ k • Y l :=
  no_label_in_cycle_le hy.1 (stationary_of_minimizes hy) (Separation.minimizer_ceiling hy).le F cap f inj edges hl hstar w hw hk
#print axioms no_label_in_cycle_le
#print axioms no_label_in_cycle
end T20.GeometrySupportAngle
