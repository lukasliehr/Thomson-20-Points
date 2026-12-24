import T20.FaceRoot
import T20.FaceTilePhysical
import T20.FaceTileBoundN8X0Y0Z0
namespace T20.FaceRoot
open FaceTile Finset
noncomputable section
theorem packet_price {p : Page} {i f : Nat} (pass : check p i f=true)
    (g : Compact) (mem : g∈parts (record p i f)) (j : Lane) (sel : g.bits.testBit j.val=true)
    (w : Corner → ℝ) (h0 : ∀ c,0≤w c) (h1 : ∑ c,w c=1)
    (support : 0 ≤ ∑ c,w c * ((original layer8 tileN8X0Y0Z0).support c j:ℝ))
    (θ : Axis → ℝ) (χ : Angle → ℝ)
    (lo : ∀ a, FaceCell.mean w (fun c => (readN layer8 tileN8X0Y0Z0 j c a.val:ℝ))-(readE layer8 tileN8X0Y0Z0 j (1+a.val):ℝ) ≤ θ a)
    (hi : ∀ a, θ a ≤ FaceCell.mean w (fun c => (readN layer8 tileN8X0Y0Z0 j c a.val:ℝ))+(readE layer8 tileN8X0Y0Z0 j (4+a.val):ℝ))
    (upper : ∀ k, χ k ≤ FaceCell.mean w (fun c => (readN layer8 tileN8X0Y0Z0 j c (4+k.val):ℝ))+(readE layer8 tileN8X0Y0Z0 j (7+k.val):ℝ))
    (nonneg : ∀ k,0≤(inputFace (profile p i f) (fee p i f)).lam k) :
    let F := inputFace (profile p i f) (fee p i f)
    (fee p i f:ℝ) ≤ FaceCell.mean w (fun c => (FaceCell.lineAt (asCell F layer8 tileN8X0Y0Z0 j) c:ℝ)) +
       ((∑ a,(F.mu a:ℝ)*θ a) - ∑ k,(F.lam k:ℝ)*χ k)/16384 :=
  price_of_run _ _ _ _ _ _ boundN8X0Y0Z0 stripes_checked (run_of_check pass)
    (compactGroup g) (List.mem_map.mpr ⟨g,mem,rfl⟩) j ((inflate_bit _ _).trans sel) w h0 h1 support θ χ lo hi upper nonneg
#print axioms packet_price
end
end T20.FaceRoot
