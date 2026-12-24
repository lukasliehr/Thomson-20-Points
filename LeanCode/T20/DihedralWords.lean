import T20.DihedralInterpolation
import T20.GridCosine8Complete
namespace T20.Dihedral
open Interpolation AngleCells
noncomputable section

theorem words_bound (ax : Fin 3) (n : Nat) {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good)
    {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (row : Fin 8 → ℤ) (loss : ℤ)
    (cut : let q := rotated u v w ax; budget n q.1 q.2.1 q.2.2 ≤ (loss:ℚ))
    (vertex : ∀ p, 2^24 * vertexValues (rotatedVal ax n) (segFor u.x a.1 hs) (segFor v.x b.1 ht) (segFor w.x c.1 hd) p ≤ (row p:ℝ)) :
    (2^24:ℝ)*rotatedVal ax n (GridSupport.lerp s u.x.lo u.x.hi) (GridSupport.lerp t v.x.lo v.x.hi)
      (GridSupport.lerp d w.x.lo w.x.hi) ≤ FaceCell.mean (GridSupport.weight s t d) (fun p => (row p:ℝ)) + (loss:ℝ) := by
  have upper := interpolate ax n a b c hs ht hd
  have bound := (Rat.cast_le (K:=ℝ)).2 cut
  rw [Rat.cast_intCast] at bound
  apply upper.trans
  apply add_le_add _ bound
  unfold FaceCell.mean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (vertex p) (GridSupport.weight_nonneg hs ht hd p)

def corner8 (i j k : Fin 8) (a : Fin 3) (e : Fin 4) (p : Fin 8) :=
  Support8.rCos (Support8.subnode i (p.val.testBit 0)) (Support8.subnode j (p.val.testBit 1))
    (Support8.subnode k (p.val.testBit 2)) (a.val*4+e.val)
private theorem node8 (i j k : Support8.Node) (a : Fin 3) (e : Fin 4) :
    2^24*rotatedVal a (2*e.val+1) (Support8.knots i) (Support8.knots j) (Support8.knots k) ≤
    (Support8.rCos i j k (a.val*4+e.val):ℝ) := by
  have h := Support8.allCosines i j k a e
  fin_cases a <;>
    rw [mul_comm (2^24:ℝ)] <;> apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^24)).mp <;>
    simpa [rotatedVal,rotated,Support8.coords,val_cos,Support8.S, show (2:ℝ)^24=16777216 by norm_num, Fin.ext_iff] using h

private theorem bounds8 : ∀ i : Fin 8, (bin 2 i).x.lo = Support8.low i ∧ (bin 2 i).x.hi = Support8.high i := by decide +kernel
private theorem good8 (i : Fin 8) : (bin 2 i).Good := bands 0 i

/-- Error bound in the exact signed units of the work/face64 interpolation stream. -/
theorem physical8_from (i j k : Fin 8) (cut : check8 i j k) (hx : 0≤Support8.err i j k)
    (a : Fin 3) (e : Fin 4) {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let atX (i : Fin 8) (s : ℝ) := GridSupport.lerp s (Support8.low i) (Support8.high i)
    2^24*rotatedVal a (2*e.val+1) (atX i s) (atX j t) (atX k d) ≤
      FaceCell.mean (GridSupport.weight s t d) (fun p => (corner8 i j k a e p:ℝ)) + (loss8 i j k a e:ℝ) := by
  have vertex : ∀ p, 2^24 * vertexValues (rotatedVal a (2*e.val+1)) (segFor (bin 2 i).x (good8 i).1 hs)
      (segFor (bin 2 j).x (good8 j).1 ht) (segFor (bin 2 k).x (good8 k).1 hd) p ≤ (corner8 i j k a e p:ℝ) := by
    intro p
    unfold vertexValues segFor GridSupport.corner corner8 Support8.subnode
    simp only [(bounds8 _).1,(bounds8 _).2]
    cases ex : p.val.testBit 0 <;> cases ey : p.val.testBit 1 <;> cases ez : p.val.testBit 2 <;>
      simp only [ex,ey,ez,Bool.false_eq_true,if_false,if_true,↓reduceIte] <;> exact node8 _ _ _ _ _
  have out := words_bound a (2*e.val+1) (good8 i) (good8 j) (good8 k) hs ht hd _ _ (cut hx a e) vertex
  simpa only [(bounds8 _).1,(bounds8 _).2] using out
#print axioms physical8_from
end
end T20.Dihedral
