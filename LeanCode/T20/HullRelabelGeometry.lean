import T20.CaseGeometry
import T20.Stationary
namespace T20.CaseGeometry
open Finset
noncomputable section

theorem tri_relabel {m n : ℕ} (σ : Equiv.Perm Label)
    (h : ∀ i j, adjacent m i j = adjacent n (σ i) (σ j)) (i j k : Label) :
    triangle m i j k ↔ triangle n (σ i) (σ j) (σ k) := by simp [triangle,h,σ.injective.eq_iff]

theorem face_relabel {m n : ℕ} (σ : Equiv.Perm Label)
    (h : ∀ i j, adjacent m i j = adjacent n (σ i) (σ j)) (s : Finset Label) :
    s ∈ faces m ↔ s.map σ.toEmbedding ∈ faces n := by
  simp only [faces,mem_filter,mem_powersetCard,subset_univ,true_and,card_map]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro p a ha b hb ab
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    exact (h i j).symm.trans (p i hi j hj (fun e => ab (congrArg σ e)))
  · intro p a ha b hb ab
    exact (h a b).trans (p (σ a) (mem_map.mpr ⟨a,ha,rfl⟩) (σ b) (mem_map.mpr ⟨b,hb,rfl⟩) (σ.injective.ne ab))

theorem cell_relabel (σ : Equiv.Perm Label) (Y : Config) (s : Finset Label) :
    geomCell (Y ∘ σ) s = geomCell Y (s.map σ.toEmbedding) := by
  unfold geomCell
  rw [Finset.coe_map,Set.image_image]
  rfl

theorem incidence_relabel {m n : ℕ} (σ : Equiv.Perm Label)
    (h : ∀ i j, adjacent m i j = adjacent n (σ i) (σ j)) (i j : Label) :
    ((univ : Finset Label).filter fun k => triangle m i j k).map σ.toEmbedding =
    (univ.filter fun k => triangle n (σ i) (σ j) k) := by
  ext k
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact (tri_relabel σ h i j l).mp hl
  · intro v
    exact ⟨σ.symm k,(tri_relabel σ h i j (σ.symm k)).mpr (by simpa using v),σ.apply_symm_apply _⟩

private def sector (m : ℕ) (Y : Config) (i j k : Label) :=
  if triangle m i j k then angle (product Y j k) (product Y i j) (product Y i k) else 0

private theorem sector_symm {m} (sy : ∀ i j, adjacent m i j=adjacent m j i)
    (Y : Config) (i j k : Label) : sector m Y i j k = sector m Y i k j := by
  have t (j k : Label) : triangle m i j k → triangle m i k j := by
    rintro ⟨a,b,c,e,f,g⟩
    exact ⟨c.symm,b.symm,a.symm,(sy _ _).trans g,(sy _ _).trans f,(sy _ _).trans e⟩
  simp only [sector,propext (Iff.intro (t j k) (t k j))]
  split
  · unfold angle
    rw [show product Y j k=product Y k j from real_inner_comm _ _,mul_comm (product Y i j) (product Y i k),
      mul_comm (1-(product Y i j)^2)]
  · rfl

private theorem angle_twice {m} (sy : ∀ i j, adjacent m i j=adjacent m j i)
    (Y : Config) (i : Label) :
    (∑ j, ∑ k, sector m Y i j k) = 2*(∑ j,∑ k, if j < k ∧ triangle m i j k then
      angle (product Y j k) (product Y i j) (product Y i k) else 0) := by
  have h := sum_diag_cross univ (sector m Y i)
  have diag (j : Label) : sector m Y i j j = 0 := by simp [sector,triangle]
  simp only [diag,sum_const_zero,zero_add] at h
  rw [h,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sector_symm sy Y i k j]
  by_cases o : j<k <;> by_cases v : triangle m i j k <;> simp [sector,o,v,two_mul]

theorem angles_relabel {m n} (σ : Equiv.Perm Label) (Y : Config)
    (h : ∀ i j, adjacent m i j=adjacent n (σ i) (σ j)) (sy : ∀ i j, adjacent n i j=adjacent n j i)
    (sum : ∀ i, (∑ j,∑ k, if j < k ∧ triangle n i j k then
      angle (product Y j k) (product Y i j) (product Y i k) else 0) = 2*Real.pi) :
    ∀ i, (∑ j,∑ k, if j < k ∧ triangle m i j k then
      angle (product (Y∘σ) j k) (product (Y∘σ) i j) (product (Y∘σ) i k) else 0) = 2*Real.pi := by
  intro i
  have symmM x y := (h x y).trans ((sy _ _).trans (h y x).symm)
  have eq (j k : Label) : sector m (Y∘σ) i j k = sector n Y (σ i) (σ j) (σ k) := by simp only [sector,tri_relabel σ h]; rfl
  have sums : (∑ j,∑ k,sector m (Y∘σ) i j k) = ∑ j,∑ k,sector n Y (σ i) j k := by
    simp_rw [eq,Equiv.sum_comp σ]
    exact Equiv.sum_comp σ (fun j => ∑ k, sector n Y (σ i) j k)
  rw [angle_twice symmM,angle_twice sy,sum] at sums
  linarith only [sums]
#print axioms angles_relabel
end
end T20.CaseGeometry
