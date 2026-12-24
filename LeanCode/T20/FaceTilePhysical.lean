import T20.FaceTileRun
namespace T20.FaceTile
open Finset
noncomputable section
def asCell (f : Face) (l : Layer) (t : Position) (j : Lane) : FaceCell.Data where
  line a := f.line a (index j a)
  mu := f.mu
  lam := f.lam
  theta c a := readN l t j c a.val
  cosine c k := readN l t j c (4+k.val)
  support c := readN l t j c 3
  pos a := readE l t j (1+a.val)
  neg a := readE l t j (4+a.val)
  dihed k := readE l t j (7+k.val)
  supportErr := readE l t j 0

private theorem signed_angle (m theta pos neg : ℤ) :
    m*(if 0<m then theta-pos else theta+neg) = m*theta - |m| * (if 0<m then pos else neg) := by
  by_cases h : 0<m
  · simp only [if_pos h,abs_of_pos h]; ring
  · simp only [if_neg h,abs_of_nonpos (le_of_not_gt h)]; ring

theorem original_value (f : Face) (l : Layer) (t : Position) (j : Lane) (c : Corner) :
    let cell := asCell f l t j
    value f (original l t) c j = (FaceCell.lineAt cell c:ℝ)+(FaceCell.numerator cell c:ℝ)/16384 := by
  let cell := asCell f l t j
  have ang (a : Axis) :
      f.mu a*(if 0<f.mu a then (original l t).anglePos c a j else (original l t).angleNeg c a j) =
      cell.mu a * cell.theta c a - FaceCell.charge cell a := signed_angle (f.mu a) _ _ _
  have cos (k : Angle) : f.lam k*(original l t).chord c k j = -(cell.lam k*(cell.cosine c k+cell.dihed k)) := by
    dsimp [original,cell,asCell]; ring
  have actual : residual f (original l t) c j = 16384*(FaceCell.lineAt cell c-f.threshold)+FaceCell.numerator cell c := by
    unfold residual FaceCell.numerator
    simp only [ang,cos,sum_neg_distrib]
    change 16384*(FaceCell.lineAt cell c-f.threshold)+_ + -_ = _
    ring
  change (f.threshold:ℝ)+(residual f (original l t) c j:ℝ)/16384 = (FaceCell.lineAt cell c:ℝ)+(FaceCell.numerator cell c:ℝ)/16384
  rw [actual]; push_cast; ring

theorem price_of_run (f : Face) (l : Layer) (t : Position) (u : Payload) (s : Stripes) (groups : List Group)
    (hc : Columns u (original l t)) (hs : StripeValues s) (pass : run f (decode u s) groups = true)
    (g : Group) (hg : g∈groups) (j : Lane) (sel : selected g.mask j = true)
    (w : Corner → ℝ) (h0 : ∀ i,0≤w i) (h1 : ∑ i,w i=1)
    (support : 0 ≤ ∑ i,w i*((original l t).support i j:ℝ)) (θ : Axis → ℝ) (χ : Angle → ℝ)
    (lo : ∀ a, FaceCell.mean w (fun c => (readN l t j c a.val:ℝ))-(readE l t j (1+a.val):ℝ) ≤ θ a)
    (hi : ∀ a, θ a ≤ FaceCell.mean w (fun c => (readN l t j c a.val:ℝ))+(readE l t j (4+a.val):ℝ))
    (upper : ∀ k,χ k ≤ FaceCell.mean w (fun c => (readN l t j c (4+k.val):ℝ))+(readE l t j (7+k.val):ℝ))
    (nonneg : ∀ k,0 ≤ f.lam k) :
    (f.threshold:ℝ) ≤ FaceCell.mean w (fun c => (FaceCell.lineAt (asCell f l t j) c:ℝ)) +
      ((∑ a,(f.mu a:ℝ)*θ a) - ∑ k,(f.lam k:ℝ)*χ k)/16384 := by
  let cell := asCell f l t j
  have numeric := mean_of_run f l t u s groups hc hs pass g hg j sel w h0 h1 support
  have transported := FaceCell.numerator_mean cell w h1 θ χ lo hi upper nonneg
  change _ ≤ (∑ a,(f.mu a:ℝ)*θ a)-∑ k,(f.lam k:ℝ)*χ k at transported
  have eq : (∑ c,w c*value f (original l t) c j) = FaceCell.mean w (fun c => (FaceCell.lineAt cell c:ℝ)) +
      FaceCell.mean w (fun c => (FaceCell.numerator cell c:ℝ))/16384 := by
    simp only [original_value,FaceCell.mean,mul_add,mul_div_assoc',sum_add_distrib,sum_div,cell]
  change (f.threshold:ℝ) ≤ FaceCell.mean w (fun c => (FaceCell.lineAt cell c:ℝ)) + _
  linarith only [numeric,eq,transported]
#print axioms price_of_run
end
end T20.FaceTile
