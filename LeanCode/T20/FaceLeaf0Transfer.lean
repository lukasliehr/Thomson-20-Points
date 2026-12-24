import T20.FaceLeaf0PhysicalDomain
namespace T20.FaceLeaf0
open Finset
noncomputable section
def node (b : Cube) (i : Corner) (k : Fin 18) := field (nSlab b i) (ni b i) k
def loss (b : Cube) (k : Fin 18) := field (cSlab b) (ci b) k
def components (f : Facet) (b : Cube) : FaceCell.Data where
  line := fun _ _ => 0
  mu := mu f
  lam := lam f
  theta := fun i a => node b i ⟨a.val,by omega⟩
  cosine := fun i k => node b i ⟨3+k.val,by omega⟩
  pos := fun a => loss b ⟨a.val,by omega⟩
  neg := fun a => loss b ⟨3+a.val,by omega⟩
  dihed := fun k => loss b ⟨6+k.val,by omega⟩
  support := fun i => rawSupport (nSlab b i) (ni b i)
  supportErr := rawSupport (cSlab b) (ci b)
private theorem slabFlags (b : Cube) (i : Corner) :
    (nSlab b i).val < 26 ∧ ¬(cSlab b).val < 26 := by
  have t : ∀ fine : Bool, ∀ x : Fin (n fine), ∀ bit : Bool,
      (ns fine (x.val+bit.toNat)).val<26 ∧ ¬(es fine x).val<26 := by decide +kernel
  exact t b.fine b.x (i.val.testBit 0)
private theorem signs (m p n : ℤ) :
    max 0 m*p+max 0 (-m)*n = |m| * (if 0<m then p else n) := by
  by_cases h : 0<m
  · simp [h,abs_of_pos h,max_eq_right h.le,max_eq_left (neg_nonpos.mpr h.le)]
  · have hm := le_of_not_gt h
    simp [h,abs_of_nonpos hm,max_eq_left hm,max_eq_right (neg_nonneg.mpr hm)]

set_option maxHeartbeats 2000000 in
theorem numerator_eq (f : Facet) (b : Cube) (i : Corner) :
    scalar f (nSlab b i) (ni b i) - scalar f (cSlab b) (ci b) = FaceCell.numerator (components f b) i := by
  have nEq : (∑ k, weights f (nSlab b i) k * node b i k) =
      (∑ a, mu f a * (components f b).theta i a) - ∑ k, lam f k*(components f b).cosine i k := by
    simp only [weights,if_pos (slabFlags b i).1,components,Fin.sum_univ_succ]
    change mu f 0 * node b i 0 + (mu f 1 * node b i 1 + (mu f 2 * node b i 2 + ((-lam f 0) * node b i 3 + ((-lam f 1) * node b i 4 + ((-lam f 2) * node b i 5 + ((-lam f 3) * node b i 6 + ((-lam f 4) * node b i 7 + ((-lam f 5) * node b i 8 + ((-lam f 6) * node b i 9 + ((-lam f 7) * node b i 10 + ((-lam f 8) * node b i 11 + ((-lam f 9) * node b i 12 + ((-lam f 10) * node b i 13 + ((-lam f 11) * node b i 14 + (0 * node b i 15 + (0 * node b i 16 + (0 * node b i 17 + (0)))))))))))))))))) = (mu f 0 * node b i 0 + (mu f 1 * node b i 1 + (mu f 2 * node b i 2 + (0)))) - (lam f 0 * node b i 3 + (lam f 1 * node b i 4 + (lam f 2 * node b i 5 + (lam f 3 * node b i 6 + (lam f 4 * node b i 7 + (lam f 5 * node b i 8 + (lam f 6 * node b i 9 + (lam f 7 * node b i 10 + (lam f 8 * node b i 11 + (lam f 9 * node b i 12 + (lam f 10 * node b i 13 + (lam f 11 * node b i 14 + (0)))))))))))))
    ring
  have eEq : (∑ k, weights f (cSlab b) k * loss b k) =
      (∑ a, FaceCell.charge (components f b) a) + ∑ k, lam f k*(components f b).dihed k := by
    simp only [weights,if_neg (slabFlags b i).2,components,FaceCell.charge,Fin.sum_univ_succ]
    change max 0 (mu f 0) * loss b 0 + (max 0 (mu f 1) * loss b 1 + (max 0 (mu f 2) * loss b 2 + (max 0 (-mu f 0) * loss b 3 + (max 0 (-mu f 1) * loss b 4 + (max 0 (-mu f 2) * loss b 5 + (lam f 0 * loss b 6 + (lam f 1 * loss b 7 + (lam f 2 * loss b 8 + (lam f 3 * loss b 9 + (lam f 4 * loss b 10 + (lam f 5 * loss b 11 + (lam f 6 * loss b 12 + (lam f 7 * loss b 13 + (lam f 8 * loss b 14 + (lam f 9 * loss b 15 + (lam f 10 * loss b 16 + (lam f 11 * loss b 17 + (0)))))))))))))))))) = ((|mu f 0| * (if 0 < mu f 0 then loss b 0 else loss b 3)) + ((|mu f 1| * (if 0 < mu f 1 then loss b 1 else loss b 4)) + ((|mu f 2| * (if 0 < mu f 2 then loss b 2 else loss b 5)) + (0)))) + (lam f 0 * loss b 6 + (lam f 1 * loss b 7 + (lam f 2 * loss b 8 + (lam f 3 * loss b 9 + (lam f 4 * loss b 10 + (lam f 5 * loss b 11 + (lam f 6 * loss b 12 + (lam f 7 * loss b 13 + (lam f 8 * loss b 14 + (lam f 9 * loss b 15 + (lam f 10 * loss b 16 + (lam f 11 * loss b 17 + (0)))))))))))))
    rw [← signs (mu f 0) (loss b 0) (loss b 3),← signs (mu f 1) (loss b 1) (loss b 4),← signs (mu f 2) (loss b 2) (loss b 5)]
    ring
  change (∑ k, weights f (nSlab b i) k * node b i k) - (∑ k, weights f (cSlab b) k * loss b k) = _
  rw [nEq,eEq]
  simp only [FaceCell.numerator,sum_sub_distrib,mul_add,sum_add_distrib,components]
  ring
/-- Transport the actual integer face projection through signed interpolation enclosures.
Angles and dihedral expressions in this lemma use the table's scale 2^24. -/
theorem contribution_le (f : Facet) (b : Cube) (w : Distribution b) (θ : Axis → ℝ) (χ : Fin 12 → ℝ)
    (hl : ∀ a, FaceCell.mean w.mass (fun i => ((components f b).theta i a:ℝ)) - ((components f b).pos a:ℝ) ≤ θ a)
    (hh : ∀ a, θ a ≤ FaceCell.mean w.mass (fun i => ((components f b).theta i a:ℝ)) + ((components f b).neg a:ℝ))
    (hd : ∀ k, χ k ≤ FaceCell.mean w.mass (fun i => ((components f b).cosine i k:ℝ)) + ((components f b).dihed k:ℝ)) :
    contribution f b w ≤ FaceCell.mean w.mass (fun i => (localLine f b i:ℝ)) +
      ((∑ a,(mu f a:ℝ)*θ a) - ∑ k,(lam f k:ℝ)*χ k)/16384 := by
  have hk := FaceCell.numerator_mean (components f b) w.mass w.total θ χ hl hh hd (fun k => (dihedral f k).2.1)
  change FaceCell.mean w.mass (fun i => (FaceCell.numerator (components f b) i:ℝ)) ≤
    (∑ a,(mu f a:ℝ)*θ a) - ∑ k,(lam f k:ℝ)*χ k at hk
  have e : contribution f b w = FaceCell.mean w.mass (fun i => (localLine f b i:ℝ)) +
      FaceCell.mean w.mass (fun i => (FaceCell.numerator (components f b) i:ℝ))/16384 := by
    simp only [contribution,FaceCell.mean,← Int.cast_sub,numerator_eq,mul_add,mul_div_assoc',sum_add_distrib,sum_div]
  linarith only [e,hk]
#print axioms contribution_le
end
end T20.FaceLeaf0
