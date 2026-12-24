import T20.RefPrice.Poly
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)

def sourceFace (s : T) := triangle mask0
  (sourcePerm (u s)) (sourcePerm (v s)) (sourcePerm (w s))

instance (s : T) : Decidable (sourceFace s) := by unfold sourceFace; infer_instance

theorem short_support {x y z : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (h : 0 ≤ supportPoly x y z 0.805) : 0 ≤ supportPoly x y z 0.798 := by
  have prod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) (sub_nonneg.mpr hz)
  norm_num [supportPoly] at h ⊢
  linarith only [h,prod]

theorem dot_le {Y : Config} (a : admissible Y) (i j : Label) : product Y i j ≤ 1 := by
  simp only [product]
  have s := sq_nonneg ‖Y i-Y j‖
  rw [norm_sub_sq_real,a.2,a.2] at s
  linarith only [s]

def supportR (x y z : R) : R :=
  determinant x y z - Circuit.frac (2*(399/500)^2/(1-(399/500)^2)) *
    (R.nat 1-x)*(R.nat 1-y)*(R.nat 1-z)

theorem support_at (W : Certificate) (Y : Config) (s : T) :
    value W Y s (supportR (U W s 0) (U W s 1) (U W s 2)) =
      supportPoly (product Y (v s) (w s)) (product Y (u s) (w s)) (product Y (u s) (v s)) 0.798 := by
  have a := t0 W Y s
  have b := t1 W Y s
  have c := t2 W Y s
  have d := det_value W Y s
  unfold value at a b c d ⊢
  simp only [supportR,R.val_sub,R.val_mul,Circuit.frac_val,R.val_nat,Nat.cast_one,d,a,b,c]
  norm_num [Bern.det,supportPoly]
  ring

def relabel (Y : Config) : Config := Y ∘ sourcePerm

theorem relabel_ok {Y : Config} (a : admissible Y) : admissible (relabel Y) :=
  ⟨a.1.comp sourcePerm.injective,fun i => a.2 (sourcePerm i)⟩

def mult (W : Certificate) (s : T) (ρ : A → A) (j : ℕ) :=
  if j=2 then supportR (U W s 0) (U W s 1) (U W s 2)
  else weight W s ρ j

theorem safe_mult {t : Task} {W : Certificate} {Y : Config} {s : T} {j : ℕ}
    (bounds : Fits t W) (hy : admissible Y) (hull : Hull mask0 Y)
    (box : InBox (domain t) (relabel Y)) (ρ : A → A) (h : j=2 → sourceFace s) :
    0 ≤ value W (relabel Y) s (mult W s ρ j) := by
  have mat : arg W (relabel Y) s (ρ (Fin.ofNat 3 j)) ∈ Set.Icc (-1:ℝ) 1 :=
    Single.normalized (inside bounds box _)
  have e := xval W (relabel Y) s (ρ (Fin.ofNat 3 j))
  unfold value at e
  unfold mult
  split_ifs with q
  · rw [support_at]
    exact short_support (dot_le (relabel_ok hy) ..) (dot_le (relabel_ok hy) ..)
      (dot_le (relabel_ok hy) ..) (hull.supportNonnegative _ _ _ (h q))
  · rw [weight]
    simp only [if_neg q]
    split_ifs
    · simp [value]
    · rw [det_value]
      exact Bern.gram_det (relabel_ok hy) _ _ _
    · rw [value,R.val_add,R.val_nat,Nat.cast_one,e]
      linarith only [mat.1]
    · rw [value,R.val_sub,R.val_nat,Nat.cast_one,e]
      exact sub_nonneg.mpr mat.2

#print axioms safe_mult
end
end T20.ReferenceStage.Price
