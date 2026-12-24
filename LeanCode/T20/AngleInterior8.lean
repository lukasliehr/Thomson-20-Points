import T20.Angles8Complete
import T20.AngleCuts8Checked
import T20.AngleInterpolation
namespace T20.AngleCells
noncomputable section
open CertRange AngleCurvature Interpolation SphericalAngle
abbrev Node := Support8.Node
theorem regular8 : ∀ i : C, regular (cell8 i) := by
  unfold regular
  decide +kernel
theorem knot8 (i : Node) : C17Angles8.knot i.val = (Support8.knots i:ℝ) := by
  fin_cases i
  · change (273608:ℝ)/1000000 = (Support8.knots 0:ℝ)
    calc
      _ = ((273608/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (273608:ℚ)/1000000 = Support8.knots 0 by decide +kernel)
  · change (349304:ℝ)/1000000 = (Support8.knots 1:ℝ)
    calc
      _ = ((349304/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (349304:ℚ)/1000000 = Support8.knots 1 by decide +kernel)
  · change (425000:ℝ)/1000000 = (Support8.knots 2:ℝ)
    calc
      _ = ((425000/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (425000:ℚ)/1000000 = Support8.knots 2 by decide +kernel)
  · change (492500:ℝ)/1000000 = (Support8.knots 3:ℝ)
    calc
      _ = ((492500/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (492500:ℚ)/1000000 = Support8.knots 3 by decide +kernel)
  · change (560000:ℝ)/1000000 = (Support8.knots 4:ℝ)
    calc
      _ = ((560000/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (560000:ℚ)/1000000 = Support8.knots 4 by decide +kernel)
  · change (617500:ℝ)/1000000 = (Support8.knots 5:ℝ)
    calc
      _ = ((617500/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (617500:ℚ)/1000000 = Support8.knots 5 by decide +kernel)
  · change (675000:ℝ)/1000000 = (Support8.knots 6:ℝ)
    calc
      _ = ((675000/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (675000:ℚ)/1000000 = Support8.knots 6 by decide +kernel)
  · change (726500:ℝ)/1000000 = (Support8.knots 7:ℝ)
    calc
      _ = ((726500/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (726500:ℚ)/1000000 = Support8.knots 7 by decide +kernel)
  · change (778000:ℝ)/1000000 = (Support8.knots 8:ℝ)
    calc
      _ = ((778000/1000000:ℚ):ℝ) := by norm_num
      _ = _ := congrArg (fun q : ℚ => (q:ℝ)) (show (778000:ℚ)/1000000 = Support8.knots 8 by decide +kernel)
def iWord (i j k : Node) (axis : Fin 3) : ℤ :=
  Support8.readI32 (FacePilot.Data.node i) ((j.val*9+k.val)*16+axis.val)
theorem nodeAgreement : ∀ (i j k : Node) (axis : Fin 3),
    iWord i j k axis = (C17Angles8.dataWord i j k axis:ℤ) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem real_node (i j k : Node) :
    let θ := angle (Support8.knots i) (Support8.knots j) (Support8.knots k)
    (iWord i j k 0:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ (iWord i j k 0:ℝ)+1 := by
  have h := (C17Angles8.allAngles i j k).1
  change (C17Angles8.dataWord i j k 0:ℝ)/16777216 < Real.arccos (C17Angles8.sphereCos i j k) ∧
    Real.arccos (C17Angles8.sphereCos i j k) < ((C17Angles8.dataWord i j k 0:ℝ)+1)/16777216 at h
  simp only [C17Angles8.sphereCos,knot8] at h
  rw [nodeAgreement]
  push_cast
  simp only [Fin.val_zero] 
  unfold angle
  constructor <;> linarith only [h.1,h.2]

def nodeCorner (i j k : C) (field : Fin 3) (p : Fin 8) := iWord
  (Support8.subnode i (p.val.testBit 0)) (Support8.subnode j (p.val.testBit 1))
    (Support8.subnode k (p.val.testBit 2)) field

def val8 (i : C) (s : ℝ) := GridSupport.lerp s (Support8.low i) (Support8.high i)

theorem physical8 (i j k : C) {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (active : 0 ≤ Support8.err i j k) :
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (nodeCorner i j k 0 p : ℝ))
    M-(loss8 i j k false 0:ℝ) ≤ (2^24:ℝ)* angle (val8 i s) (val8 j t) (val8 k d) ∧
      (2^24:ℝ)*angle (val8 i s) (val8 j t) (val8 k d) ≤ M+(loss8 i j k true 0:ℝ) := by
  have cuts := allCuts8 i j k active
  apply physical_interpolation (regular8 i) (regular8 j) (regular8 k) cuts.1 hs ht hd _ (cuts.2 0 false) (cuts.2 0 true)
  intro p
  unfold vertexValues segFor cell8 GridSupport.corner nodeCorner Support8.subnode
  cases ex : p.val.testBit 0 <;> cases ey : p.val.testBit 1 <;> cases ez : p.val.testBit 2 <;>
    simp only [ex,ey,ez,Bool.false_eq_true,if_false,if_true,↓reduceIte] <;>
    exact real_node _ _ _
#print axioms physical8
end
end T20.AngleCells
