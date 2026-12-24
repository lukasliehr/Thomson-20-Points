import T20.FaceLeaf0Enclosure
import T20.AngleInterior8All
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
def hasEnds (e : Edge) (x y : Labels) := samePair (first e) (lastV e) x y
instance (e : Edge) (x y : Labels) : Decidable (hasEnds e x y) := by unfold hasEnds; infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem cyclic : ∀ (f : Facet) (a : Axis),
    let v := third (occAt f a)
    let e := edgeOf f a
    let x := edgeOf f (a+1); let y := edgeOf f (a+2)
    (hasEnds x v (first e) ∧ hasEnds y v (lastV e)) ∨ (hasEnds y v (first e) ∧ hasEnds x v (lastV e)) := by decide +kernel

private theorem matchProduct (Y : Config) {e : Edge} {x y : Labels} (h : hasEnds e x y) :
    product Y (first e) (lastV e) = product Y x y := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b]; exact real_inner_comm _ _

theorem cyclic_sides (Y : Config) (f : Facet) (a : Axis) :
    let v := third (occAt f a); let e := edgeOf f a
    let x := productAt Y f (a+1); let y := productAt Y f (a+2)
    (x=product Y v (first e) ∧ y=product Y v (lastV e)) ∨ (y=product Y v (first e) ∧ x=product Y v (lastV e)) :=
  (cyclic f a).elim (fun z => Or.inl ⟨matchProduct Y z.1,matchProduct Y z.2⟩)
    (fun z => Or.inr ⟨matchProduct Y z.1,matchProduct Y z.2⟩)

theorem cyclic_angle (Y : Config) (f : Facet) (a : Axis) :
    angleAt Y (occAt f a) = SphericalAngle.angle (productAt Y f a) (productAt Y f (a+1)) (productAt Y f (a+2)) := by
  have swap (u v w : ℝ) : CaseGeometry.angle u v w = SphericalAngle.angle u w v := by
    unfold CaseGeometry.angle SphericalAngle.angle; rw [mul_comm v w,mul_comm (1-v^2) (1-w^2)]
  rcases cyclic_sides Y f a with ⟨x,y⟩|⟨y,x⟩
  · rw [x,y]; rfl
  · rw [x,y]; exact swap _ _ _

theorem theta_at (Y : Config) (f : Facet) (a : Axis) :
    AngleCells.thetaAt (productAt Y f 0) (productAt Y f 1) (productAt Y f 2) a = angleAt Y (occAt f a) := by
  rw [cyclic_angle]; fin_cases a <;> rfl

theorem cyclic_chi (Y : Config) (f : Facet) (a : Axis) :
    chi Y (occAt f a) = TwoFace.chi (productAt Y f a) (productAt Y f (a+1)) (productAt Y f (a+2)) := by
  have ip (i j : Labels) : product Y i j = product Y j i := real_inner_comm _ _
  rcases cyclic_sides Y f a with ⟨x,y⟩|⟨y,x⟩
  · rw [x,y,ip (third (occAt f a)) (first (edgeOf f a)),ip (third (occAt f a)) (lastV (edgeOf f a))]
    rfl
  · rw [x,y,ip (third (occAt f a)) (first (edgeOf f a)),ip (third (occAt f a)) (lastV (edgeOf f a))]
    have swap (u v w : ℝ) : TwoFace.chi u v w = TwoFace.chi u w v := by unfold TwoFace.chi; congr 1 <;> ring
    exact swap _ _ _

end
end T20.FaceLeaf0
