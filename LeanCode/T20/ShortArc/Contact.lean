import T20.ShortArc.WeightedHit
import T20.HullOppositeThreshold
import T20.Common.Three
open scoped RealInnerProductSpace
namespace T20.ShortArc
open CaseGeometry CaseGeometry.ArcPath Finset
noncomputable section

variable {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y)
    (hu : lowEnergy Y) (bound : Crossing.ExcludeMarked)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < ⟪n,Y i⟫)

include ha hs hu bound in
theorem missing {i j : Label} (ij : i ≠ j) (miss : ¬ Pair.PackedEdge F.mask i j) :
    ⟪Y i,Y j⟫ ≤ 0.445 := by
  by_contra! bad
  have high : 0.425 ≤ product Y i j := by exact le_trans (by norm_num : (0.425:ℝ)≤0.445) bad.le
  obtain ⟨p⟩ := hit_of_missing F ha (fun a b h => (Separation.cap0778 ha hs hu a b h).le)
    (by norm_num : (0:ℝ) ≤ 0.798) (Faceted.cap798 ha hs hu) ij (Bool.eq_false_iff.mpr miss) high
  exact (not_lt_of_ge bad.le) (p.forced ha hs hu bound ij high).1

include ha hs hu bound in
theorem endpoints {i j : Label} (ij : i ≠ j) (miss : ¬ Pair.PackedEdge F.mask i j)
    (high : 0.425 ≤ ⟪Y i,Y j⟫) :
    ∃ p : Hit Y F i j, Pair.Shared F.mask i j p.left ∧ Pair.Shared F.mask i j p.right := by
  obtain ⟨p,l,r⟩ := F.crossed ha hs hu ij miss
    ⟨le_trans (by norm_num : (0.355:ℝ)≤0.425) high,missing F ha hs hu bound ij miss⟩
  exact ⟨p,⟨l.2.2.2.2.2,r.2.2.2.2.2⟩,
    ⟨(F.mask_sym ..).trans l.2.2.2.2.1,(F.mask_sym ..).trans r.2.2.2.2.1⟩⟩

include ha hs hu cap bound in
theorem side_of_shared {i j k : Label} (ij : i ≠ j) (miss : ¬ Pair.PackedEdge F.mask i j)
    (high : 0.435 ≤ ⟪Y i,Y j⟫) (shared : Pair.Shared F.mask i j k) :
    floorSide ⟪Y i,Y j⟫ ≤ ⟪Y j,Y k⟫ := by
  obtain ⟨p,u,v⟩ := endpoints F ha hs hu bound ij miss (le_trans (by norm_num : (0.425:ℝ) ≤ 0.435) high)
  have e := p.envelope ha hs hu bound ij ⟨high,missing F ha hs hu bound ij miss⟩
  by_cases kl : k = p.left
  · rw [kl]; exact e.2.2.1
  by_cases kr : k = p.right
  · rw [kr]; exact e.2.2.2
  have part : ({k,p.left,p.right} : Finset Label) ⊆ Pair.Geometry.sharedVertices F.mask i j := by
    intro n hn
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact shared
    · exact u
    · exact v
  have count := card_le_card part
  have size : ({k,p.left,p.right} : Finset Label).card = 3 := by simp [kl,kr,p.distinct]
  rw [size] at count
  have bad := Common.three_common F ha hs hu cap i j ij count
  unfold product at bad
  linarith only [bad,high]

#print axioms side_of_shared
end
end T20.ShortArc
