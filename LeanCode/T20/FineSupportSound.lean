import T20.GridFineCells
import T20.AngleDetInterior
open Finset
namespace T20.FineCells
open CertRange GridSupport
noncomputable section

def coord (u : R) (t : ℝ) := lerp t u.lo u.hi

theorem corner_real (u v w : R) (c : Fin 8) :
    (cornerR u v w c:ℝ) = cornerS (Support8.q:ℝ) u.lo u.hi v.lo v.hi w.lo w.hi c := by
  unfold cornerR AngleCells.endpoint cornerS corner support Support8.supportQ GridSupport.support
  split <;> split <;> split <;> push_cast <;> ring

theorem support_sound {m i j k data : ℕ} (ok : supportCell m i j k data) (nw : ¬ weak m i j k)
    (r : Fin 8 → ℤ)
    (words : ∀ c, cornerR (box m i) (box m j) (box m k) c ≤ (r c:ℚ)/scale)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box m i) s) (coord (box m j) t) (coord (box m k) d)) :
    0 ≤ field m j k 0 data ∧
      0 ≤ FaceCell.mean (weight s t d) (fun c => (r c:ℝ)) + (field m j k 0 data:ℝ) := by
  let u := box m i; let v := box m j; let w := box m k
  let W := weight s t d
  let f := fun c => (cornerR u v w c:ℝ)
  let e := errQ u v w
  have w0 := weight_nonneg hs ht hd
  have w1 : ∑ c,W c=1 := weight_sum s t d
  have se : ((u.hi:ℝ)-u.lo)^2/4+((v.hi:ℝ)-v.lo)^2/4+((w.hi:ℝ)-w.lo)^2/4 = (e:ℝ) := by
    dsimp only [e,errQ]
    push_cast
    ring
  have ub : 0 ≤ FaceCell.mean W f+(e:ℝ) := by
    refine feas.trans (support_majorant s t d (Support8.q:ℝ) u.lo u.hi v.lo v.hi w.lo w.hi _ _ hs ht hd
      (fun c => (corner_real u v w c).symm.le) ?_)
    linarith only [se]
  by_cases bad : field m j k 0 data < 0
  · have neg : ∀ c, cornerR u v w c + e < 0 := (show weak m i j k ∨ _ from by simpa only [supportCell,if_pos bad] using ok).resolve_left nw
    obtain ⟨p,_,hi⟩ := exists_max_image (univ : Finset (Fin 8)) f univ_nonempty
    have av : FaceCell.mean W f ≤ f p := calc
      _ ≤ ∑ c, W c*f p := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hi c (mem_univ c)) (w0 c)
      _ = _ := by rw [←sum_mul,w1,one_mul]
    have pn := (Rat.cast_lt (K:=ℝ)).mpr (neg p)
    change _ at pn
    push_cast at pn
    change f p+(e:ℝ)<0 at pn
    exact False.elim (by linarith only [av,ub,pn])
  · refine ⟨le_of_not_gt bad,?_⟩
    have cut : e ≤ (field m j k 0 data:ℚ)/scale := by simpa only [supportCell,if_neg bad] using ok
    have hh := (Rat.cast_le (K:=ℝ)).mpr cut
    have mm : FaceCell.mean W f ≤ FaceCell.mean W (fun c => (r c:ℝ)/scale) := by
      apply sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (w0 c)
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr (words c)
    have divide : FaceCell.mean W (fun c => (r c:ℝ)/scale) = FaceCell.mean W (fun c => (r c:ℝ))/scale := by
      unfold FaceCell.mean; rw [Finset.sum_div]; apply sum_congr rfl; intro c _; ring
    rw [divide] at mm
    push_cast at hh
    change 0 ≤ FaceCell.mean W (fun c => (r c:ℝ)) + (field m j k 0 data:ℝ)
    norm_num [scale] at hh mm ⊢
    linarith only [ub,mm,hh]
#print axioms support_sound
end
end T20.FineCells
