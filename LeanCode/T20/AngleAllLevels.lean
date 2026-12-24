import T20.AngleInterior8All
namespace T20.AngleCells
open CertRange Interpolation SphericalAngle
noncomputable section

theorem det_rotate {u v w : R} {r : ℚ} (h : detPass u v w r) : detPass v w u r := by
  refine ⟨h.1,fun p => ?_⟩
  have eq : cornerD v w u p = cornerD u v w (cyc p) := by
    fin_cases p <;> dsimp [cornerD,endpoint,cyc,dpoly,Nat.testBit] <;> ring
  rw [eq]; exact h.2 _
private theorem cornerCycle (X Y Z : Segment) (f : ℝ → ℝ → ℝ → ℝ) (p : Fin 8) :
  vertexValues f Y Z X p = vertexValues (fun x y z => f y z x) X Y Z (cyc p) := by fin_cases p <;> rfl

theorem physical_all {u v w : R} {r : ℚ} (a : regular u) (b : regular v) (c : regular w)
    (h : detPass u v w r) {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (word : Fin 3 → Fin 8 → ℤ) (loss : Bool → Fin 3 → ℤ)
    (bounds : ∀ ax : Fin 3, ∀ neg : Bool, let v' := rot u v w ax
      budget neg v'.1 v'.2.1 v'.2.2 r ≤ (loss neg ax:ℚ))
    (vertex : ∀ ax p, let θ := vertexValues (fun x y z => thetaAt x y z ax) (segFor u a.2.1 hs) (segFor v b.2.1 ht) (segFor w c.2.1 hd) p
      (word ax p:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ (word ax p:ℝ)+1) (ax : Fin 3) :
    let θ := thetaAt (GridSupport.lerp s u.lo u.hi) (GridSupport.lerp t v.lo v.hi) (GridSupport.lerp d w.lo w.hi) ax
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (word ax p:ℝ))
    M-(loss false ax:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ M+(loss true ax:ℝ) := by
  let X := segFor u a.2.1 hs
  let Y := segFor v b.2.1 ht
  let Z := segFor w c.2.1 hd
  fin_cases ax
  · exact physical_interpolation a b c h hs ht hd (word 0) (bounds 0 false) (bounds 0 true) (vertex 0)
  · have vh (p : Fin 8) : (word 1 (cyc p):ℝ) ≤ (2^24:ℝ)*vertexValues angle Y Z X p ∧
        (2^24:ℝ)*vertexValues angle Y Z X p ≤ (word 1 (cyc p):ℝ)+1 := by
      rw [cornerCycle]; exact vertex 1 _
    have e := physical_interpolation b c a (det_rotate h) ht hd hs (fun p => word 1 (cyc p))
      (bounds 1 false) (bounds 1 true) vh
    dsimp only at e
    rw [cycleMean s t d (fun p => (word 1 p:ℝ))] at e
    exact e
  · have vh (p : Fin 8) : (word 2 (cyc (cyc p)):ℝ) ≤ (2^24:ℝ)*vertexValues angle Z X Y p ∧
        (2^24:ℝ)*vertexValues angle Z X Y p ≤ (word 2 (cyc (cyc p)):ℝ)+1 := by
      rw [cornerCycle,cornerCycle]; exact vertex 2 _
    have e := physical_interpolation c a b (det_rotate (det_rotate h)) hd hs ht
      (fun p => word 2 (cyc (cyc p))) (bounds 2 false) (bounds 2 true) vh
    dsimp only at e
    have a1 := cycleMean t d s (fun p => (word 2 (cyc p):ℝ))
    have a2 := cycleMean s t d (fun p => (word 2 p:ℝ))
    rw [a1,a2] at e
    exact e
#print axioms physical_all
end
end T20.AngleCells
