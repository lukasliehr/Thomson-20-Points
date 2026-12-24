import T20.FaceMeshRadial
import T20.AngleInterior8All
import T20.DihedralInterpolation
namespace T20.FaceGraph
open CaseGeometry
noncomputable section
abbrev Axis := Fin 3
abbrev Facet := Fin 36
def cornerV (m : Mesh) (f : Facet) (a : Axis) := tip m (oAt f a)
def edgeAt (m : Mesh) (f : Facet) (a : Axis) := eId m (oAt f a)
def productAt (m : Mesh) (Y : Label → V) (f : Facet) (a : Axis) := edgeProduct m Y (edgeAt m f a)
private theorem indices : ∀ (f : Facet) (a : Axis), (oAt f a).val/3=f.val ∧ (oAt f a).val%3=a.val ∧
    (a+1).val=(a.val+1)%3 ∧ (a+2).val=(a.val+2)%3 := by decide +kernel
theorem vindex {m : Mesh} (ok : check m=true) (f : Facet) (a : Axis) : (cornerV m f a).val=vertex m f a := by
  rw [cornerV,(geomValues ok 0 _).2.2.2.2,third,(indices f a).1,(indices f a).2.1]
theorem sorted_ends {m : Mesh} (ok : check m=true) (f : Facet) (a : Axis) :
    (first m (edgeAt m f a) = cornerV m f (a+1) ∧ lastV m (edgeAt m f a) = cornerV m f (a+2)) ∨
    (first m (edgeAt m f a) = cornerV m f (a+2) ∧ lastV m (edgeAt m f a) = cornerV m f (a+1)) := by
  have sides := (at_occ ok (oAt f a)).2.2.2
  rw [(indices f a).1,(indices f a).2.1,← (indices f a).2.2.1,← (indices f a).2.2.2] at sides
  have l := (geomValues ok (edgeAt m f a) (oAt f a)).2.2.1
  have r := (geomValues ok (edgeAt m f a) (oAt f a)).2.2.2.1
  have id : (edgeAt m f a).val = edge m (oAt f a) := (geomValues ok 0 _).1
  rw [id,sides.1] at l; rw [id,sides.2] at r
  rcases le_total (vertex m f (a+1).val) (vertex m f (a+2).val) with h|h
  · rw [min_eq_left h] at l; rw [max_eq_right h] at r
    exact Or.inl ⟨Fin.ext (l.trans (vindex ok _ _).symm),Fin.ext (r.trans (vindex ok _ _).symm)⟩
  · rw [min_eq_right h] at l; rw [max_eq_left h] at r
    exact Or.inr ⟨Fin.ext (l.trans (vindex ok _ _).symm),Fin.ext (r.trans (vindex ok _ _).symm)⟩

theorem opposite {m : Mesh} (ok : check m=true) (Y : Label → V) (f : Facet) (a : Axis) :
    productAt m Y f a = product Y (cornerV m f (a+1)) (cornerV m f (a+2)) := by
  rcases sorted_ends ok f a with ⟨e,h⟩|⟨e,h⟩ <;> unfold productAt edgeProduct <;> rw [e,h]
  exact real_inner_comm _ _
private theorem rot (a : Axis) : a+1+1=a+2 ∧ a+1+2=a ∧ a+2+1=a ∧ a+2+2=a+1 := by fin_cases a <;> decide
theorem cycles {m : Mesh} (ok : check m=true) (Y : Label → V) (f : Facet) (a : Axis) :
    let k := cornerV m f a; let e := edgeAt m f a
    let x := productAt m Y f (a+1); let y := productAt m Y f (a+2)
    (x=product Y k (first m e) ∧ y=product Y k (lastV m e)) ∨
    (y=product Y k (first m e) ∧ x=product Y k (lastV m e)) := by
  simp only [opposite ok,(rot a).1,(rot a).2.1,(rot a).2.2.1,(rot a).2.2.2]
  rcases sorted_ends ok f a with ⟨e,h⟩|⟨e,h⟩ <;> rw [e,h]
  · exact Or.inr ⟨rfl,real_inner_comm ..⟩
  · exact Or.inl ⟨real_inner_comm ..,rfl⟩

theorem cyclic_angle {m : Mesh} (ok : check m=true) (Y : Label → V) (f : Facet) (a : Axis) :
    polar m Y (oAt f a) = SphericalAngle.angle (productAt m Y f a) (productAt m Y f (a+1)) (productAt m Y f (a+2)) := by
  have swap (u v w : ℝ) : CaseGeometry.angle u v w = SphericalAngle.angle u w v := by unfold CaseGeometry.angle SphericalAngle.angle;rw [mul_comm v w,mul_comm (1-v^2) (1-w^2)]
  rcases cycles ok Y f a with ⟨a,b⟩|⟨b,a⟩
  · rw [a,b]; rfl
  · rw [a,b]; exact swap _ _ _
theorem angle_at {m : Mesh} (ok : check m=true) (Y : Label → V) (f : Facet) (a : Axis) :
    AngleCells.thetaAt (productAt m Y f 0) (productAt m Y f 1) (productAt m Y f 2) a = polar m Y (oAt f a) := by
  rw [cyclic_angle ok]; fin_cases a <;> rfl

theorem cyclic_chi {m : Mesh} (ok : check m=true) (Y : Label → V) (f : Facet) (a : Axis) :
    chordCos m Y (oAt f a) = TwoFace.chi (productAt m Y f a) (productAt m Y f (a+1)) (productAt m Y f (a+2)) := by
  have ip (i j : Label) : product Y i j = product Y j i := real_inner_comm _ _
  rcases cycles ok Y f a with ⟨x,y⟩|⟨y,x⟩
  · rw [x,y,ip (cornerV m f a) (first m (edgeAt m f a)),ip (cornerV m f a) (lastV m (edgeAt m f a))]; rfl
  · rw [x,y,ip (cornerV m f a) (first m (edgeAt m f a)),ip (cornerV m f a) (lastV m (edgeAt m f a))]
    have swap (u v w : ℝ) : TwoFace.chi u v w = TwoFace.chi u w v := by unfold TwoFace.chi; congr 1 <;> ring
    exact swap _ _ _
#print axioms cyclic_chi
end
end T20.FaceGraph
