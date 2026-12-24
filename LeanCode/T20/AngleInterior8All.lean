import T20.AngleInterior8
namespace T20.AngleCells
open GridSupport
noncomputable section
def cyc (p : Fin 8) : Fin 8 := ![0,2,4,6,1,3,5,7] p
private theorem eight (f : Fin 8 → ℝ) : (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  simp [Fin.sum_univ_succ,← add_assoc]
theorem cycleMean (s t d : ℝ) (F : Fin 8 → ℝ) :
    FaceCell.mean (weight t d s) (fun p => F (cyc p)) = FaceCell.mean (weight s t d) F := by
  unfold FaceCell.mean
  rw [eight,eight]
  change (1-t)*(1-d)*(1-s)*F 0+t*(1-d)*(1-s)*F 2+(1-t)*d*(1-s)*F 4+t*d*(1-s)*F 6+
    (1-t)*(1-d)*s*F 1+t*(1-d)*s*F 3+(1-t)*d*s*F 5+t*d*s*F 7 =
    (1-s)*(1-t)*(1-d)*F 0+s*(1-t)*(1-d)*F 1+(1-s)*t*(1-d)*F 2+s*t*(1-d)*F 3+
    (1-s)*(1-t)*d*F 4+s*(1-t)*d*F 5+(1-s)*t*d*F 6+s*t*d*F 7
  ring

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rotateData : ∀ i j k : C, Support8.err i j k = Support8.err j k i ∧
    (∀ neg : Bool, loss8 i j k neg 1 = loss8 j k i neg 0 ∧ loss8 i j k neg 2 = loss8 k i j neg 0) ∧
    ∀ p : Fin 8, nodeCorner j k i 0 p = nodeCorner i j k 1 (cyc p) ∧
      nodeCorner k i j 0 p = nodeCorner i j k 2 (cyc (cyc p)) := by decide +kernel

def thetaAt (x y z : ℝ) (a : Fin 3) := if a=0 then SphericalAngle.angle x y z else
  if a=1 then SphericalAngle.angle y z x else SphericalAngle.angle z x y

theorem allPhysical8 (i j k : C) {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hd : d ∈ Set.Icc 0 1) (active : 0 ≤ Support8.err i j k) (a : Fin 3) :
    let M := FaceCell.mean (weight s t d) (fun p => (nodeCorner i j k a p:ℝ))
    let v := thetaAt (val8 i s) (val8 j t) (val8 k d) a
    M-(loss8 i j k false a:ℝ) ≤ (2^24:ℝ)*v ∧ (2^24:ℝ)*v ≤ M+(loss8 i j k true a:ℝ) := by
  have eqs := rotateData i j k
  fin_cases a
  · exact physical8 _ _ _ hs ht hd active
  · have h := physical8 j k i ht hd hs (eqs.1 ▸ active)
    dsimp only at h ⊢
    have hw : (fun p => (nodeCorner j k i 0 p:ℝ)) = fun p => (nodeCorner i j k 1 (cyc p):ℝ) :=
      funext fun p => by rw [(eqs.2.2 p).1]
    rw [hw,cycleMean s t d (fun p => (nodeCorner i j k 1 p:ℝ)),← (eqs.2.1 false).1,← (eqs.2.1 true).1] at h
    exact h
  · have ac : 0 ≤ Support8.err k i j := (eqs.1.trans (rotateData j k i).1) ▸ active
    have h := physical8 k i j hd hs ht ac
    dsimp only at h ⊢
    have hw : (fun p => (nodeCorner k i j 0 p:ℝ)) = fun p => (nodeCorner i j k 2 (cyc (cyc p)):ℝ) :=
      funext fun p => by rw [(eqs.2.2 p).2]
    rw [hw] at h
    have a1 := cycleMean t d s (fun p => (nodeCorner i j k 2 (cyc p):ℝ))
    have a2 := cycleMean s t d (fun p => (nodeCorner i j k 2 p:ℝ))
    rw [a1,a2,← (eqs.2.1 false).2,← (eqs.2.1 true).2] at h
    exact h
#print axioms allPhysical8
end
end T20.AngleCells
