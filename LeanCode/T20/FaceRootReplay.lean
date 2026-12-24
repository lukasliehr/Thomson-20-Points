import T20.FaceRootCoverage
import T20.FaceRateBook
import T20.FaceRootFields
import T20.FaceRootSound
namespace T20.FaceRoot
open Routing FaceTile
noncomputable section
structure BatchPage where
  data : Page
  shape : FaceRate.Page
  graph : FaceGraph.Bank

def samePage (p : BatchPage) := p.data.source=p.shape.original
def coverage (p : BatchPage) (i f : Nat) :=
  let r := FaceRate.record p.shape (36*i+f)
  matchesPlan (parts (record p.data i f)) r
def verify (p : BatchPage) (i : Nat) (f : Fin 36) :=
  check p.data i f.val && fieldsCheck p.graph p.data i f && coverage p i f.val

theorem signed_at {p : BatchPage} {i : Nat} {f : Fin 36} (pass : verify p i f=true) (j : Lane)
    (active : 2 ≤ FaceRate.label (FaceRate.record p.shape (36*i+f.val)) 0 j.val)
    (w : Corner → ℝ) (h0 : ∀ c,0≤w c) (h1 : ∑ c,w c=1)
    (support : 0 ≤ ∑ c,w c * ((original layer8 tileN8X0Y0Z0).support c j:ℝ))
    (θ : Axis → ℝ) (χ : Angle → ℝ)
    (lo : ∀ a, FaceCell.mean w (fun c => (readN layer8 tileN8X0Y0Z0 j c a.val:ℝ))-(readE layer8 tileN8X0Y0Z0 j (1+a.val):ℝ) ≤ θ a)
    (hi : ∀ a, θ a ≤ FaceCell.mean w (fun c => (readN layer8 tileN8X0Y0Z0 j c a.val:ℝ))+(readE layer8 tileN8X0Y0Z0 j (4+a.val):ℝ))
    (upper : ∀ k, χ k ≤ FaceCell.mean w (fun c => (readN layer8 tileN8X0Y0Z0 j c (4+k.val):ℝ))+(readE layer8 tileN8X0Y0Z0 j (7+k.val):ℝ)) :
    let F := inputFace (profile p.data i f) (fee p.data i f)
    (fee p.data i f:ℝ) ≤ FaceCell.mean w (fun c => (FaceCell.lineAt (asCell F layer8 tileN8X0Y0Z0 j) c:ℝ)) +
       ((∑ a,(F.mu a:ℝ)*θ a) - ∑ k,(F.lam k:ℝ)*χ k)/16384 := by
  simp only [verify,Bool.and_eq_true_iff] at pass
  obtain ⟨g,mem,sel⟩ := covered_label pass.2 j active
  have ok := of_decide_eq_true (source_fields pass.1.2).1
  apply packet_price pass.1.1 g mem j sel w h0 h1 support θ χ lo hi upper
  intro k
  rw [(ok.2 k).2.2]; exact (ok.2 k).1
#print axioms signed_at
end
end T20.FaceRoot
