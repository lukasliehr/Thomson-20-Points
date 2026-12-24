import T20.HullSphereVerified
import T20.HullSelectedLink
import T20.HullRealization
import T20.GeometryValSevenResult
namespace T20.CaseGeometry
open Finset
noncomputable section

/-- The exact spoke, consecutive-angle and support constraints in section 9. -/
structure FanTrial (Y : Config) (d : ℕ) (q : ℝ) where
  pole : Label
  selected : Finset Label
  size : selected.card=d
  away : pole∉selected
  band : ∀ j∈selected,0.2736 ≤ product Y pole j ∧ product Y pole j≤0.778
  other : ∀ k,pole≠k → k∉selected → product Y pole k≤q
  next : Equiv.Perm ↥selected
  fresh : ∀ j,next j≠j
  skips : ∀ j,next (next j)≠j
  nonconsecutive : ∀ j k : selected,j≠k → next j≠k → next k≠j → product Y j.val k.val≤q
  angleSum : (∑ j : selected,spokeAngle Y pole j.val (next j).val)≤2*Real.pi
  support : d=8 → ∀ j : selected,0 ≤ supportPoly (product Y j.val (next j).val)
    (product Y pole (next j).val) (product Y pole j.val) 0.798

structure ValenceComparisons : Prop where
  eight : ∀ Y : Config, admissible Y → stationary Y → (∀ a b,a≠b → product Y a b≤0.778) →
    FanTrial Y 8 0.455 → 150.882234118 ≤ energy Y
  nine : ∀ Y : Config, admissible Y → stationary Y → (∀ a b,a≠b → product Y a b≤0.778) →
    FanTrial Y 9 0.465 → 150.894565800 ≤ energy Y

theorem Faceted.select_trial {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) (dn : NonedgeBounds A.mask Y)
    (i : Label) (S : Finset Label) (inc : S⊆A.neighbors i) {d : ℕ} (sz : S.card=d) (size : 3≤d)
    {q : ℝ} (lo : 0.445≤q) (outside : ∀ j,i≠j → j∉S → product Y i j≤q)
    (full : d=8 → S=A.neighbors i) : Nonempty (FanTrial Y d q) := by
  have cap := cap798 hy hs hu
  have facial := A.all_faces hy hs hu
  obtain ⟨L⟩ := A.selectedLink hy (by norm_num : (0:ℝ)≤0.798) cap facial inc (by omega)
  have adj (j) (hj : j∈S) := (A.neighbor_iff ..).mp (inc hj)
  refine ⟨⟨i,S,sz,fun h => ((A.edge i i).mp (adj i h)).1 rfl,?_,outside,L.next,L.fresh,L.skips,?_,L.angleBound,?_⟩⟩
  · intro j hj
    obtain ⟨n,s,hn,top,a,b,_⟩ := A.edge_support cap (adj j hj)
    have lower := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ)≤0.798)
      (top.trans_eq a.symm) (top.trans_eq b.symm)
    exact ⟨by unfold product;linarith only [lower],(Separation.cap0778 hy hs hu _ _ ((A.edge ..).mp (adj j hj)).1).le⟩
  · intro j k distinct jk kj
    have miss : ¬Pair.PackedEdge A.mask j k := fun e => (L.consecutive j k e).elim jk kj
    exact (dn.nonedge _ _ (fun h => distinct (Subtype.ext h)) miss).trans (by linarith only [lo])
  · intro eq j
    have tri := L.supported (full eq) j
    have t := facial (triangle_in_faces A.mask_sym tri)
    obtain ⟨n,s,hn,high,on,_⟩ := A.tile_plane cap t
    exact PhysicalFace.support_from_plane n (Y i) (Y j) (Y (L.next j)) hn (hy.2 _) (hy.2 _) (hy.2 _)
      (hy.1.ne tri.1) (on _ (by simp)) (on _ (by simp)) (on _ (by simp)) (by norm_num) high.le (by norm_num)

theorem Faceted.upper_degree {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) (dn : NonedgeBounds A.mask Y)
    (cost : ValenceComparisons) (i : Label) : (A.atlas.nbr i).card≤7 := by
  rw [A.nbr_eq]
  have pair (a b : Label) (ne : a≠b) : product Y a b ≤ 0.778 := (Separation.cap0778 hy hs hu _ _ ne).le
  by_contra! big
  by_cases eight : (A.neighbors i).card=8
  · have outside (j) (ij : i≠j) (miss : j∉A.neighbors i) : product Y i j ≤ 0.455 :=
      (dn.nonedge i j ij (fun e => miss ((A.neighbor_iff ..).mpr e))).trans (by norm_num)
    obtain ⟨t⟩ := A.select_trial hy hs hu dn i (A.neighbors i) (by rfl) eight (by decide)
      (by norm_num : (0.445:ℝ)≤0.455) outside (fun _ => rfl)
    linarith only [cost.eight Y hy hs pair t,hu]
  · let B := DegreeEvents.neighbors Y i 0.465
    have le : B.card≤6 := by
      by_contra! large
      have e := Valence.seven_energy hy hs pair i large
      linarith only [e,hu]
    have sub : B⊆A.neighbors i := by
      intro j hj
      obtain ⟨ji,high⟩ := mem_filter.mp hj
      apply (A.neighbor_iff ..).mpr
      by_contra miss
      have low := dn.nonedge i j (mem_erase.mp ji).1.symm miss
      change 0.465≤product Y i j at high
      linarith only [high,low]
    obtain ⟨S,keep,inc,sz⟩ := exists_subsuperset_card_eq sub (by omega : B.card≤9) (by omega)
    have outside (j) (ij : i≠j) (miss : j∉S) : product Y i j ≤ 0.465 := by
      by_contra! high
      exact miss (keep (mem_filter.mpr ⟨mem_erase.mpr ⟨ij.symm,mem_univ j⟩,high.le⟩))
    obtain ⟨t⟩ := A.select_trial hy hs hu dn i S inc sz (by decide)
      (by norm_num : (0.445:ℝ)≤0.465) outside (by intro impossible;omega)
    linarith only [cost.nine Y hy hs pair t,hu]
#print axioms Faceted.upper_degree
end
end T20.CaseGeometry
