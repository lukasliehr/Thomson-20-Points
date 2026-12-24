import T20.OctaRootExpansion
import T20.OctaOffset
namespace T20.Octa.EndpointRoot
open Finset FactorDot TerminalChebyshev
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

/-- The checker includes every g feature in BOTH endpoint lists in beta(), and
in the endpoint polynomial of the separate root-linear term. -/
def enabled (i : Fin 20) (k : Fin 6) (j : Fin 20) (f : Nat) :=
  RootExpansion.code i k f == 20 || RootExpansion.enabled i k j f

def feature (Y : Config) (i : Fin 20) (k : Fin 6) (j : Fin 20) (f : Nat) : ℝ :=
  if enabled i k j f then mode (RootExpansion.deg i k f) (normProduct Y i j) else 0

def weight (Y : Config) (i : Fin 20) (k : Fin 6) (c : Nat) (j : Fin 20) : ℝ :=
  let A := FactorData.roots[rootBlock i k]!
  ∑ f ∈ range A.size, (sdig 32 A[f]! c:ℝ)/2^28 * feature Y i k j f

def contribution (Y : Config) : ℝ :=
  ∑ i : Fin 20, ∑ k : Fin 6, ∑ c ∈ range FactorData.rootCols[rootBlock i k]!,
    ∑ a : Fin 20, ∑ b : Fin 20, (weight Y i k c a * weight Y i k c b) *
      TerminalRooted.circle (CaseGeometry.product Y i a) (CaseGeometry.product Y i b) (CaseGeometry.product Y a b) k.val

theorem contribution_nonneg {Y : Config} (hy : admissible Y) : 0 ≤ contribution Y :=
  sum_nonneg fun i _ => sum_nonneg fun k _ => sum_nonneg fun c _ =>
    TerminalRooted.physical_column univ (Y i) (hy.2 i) Y hy.2 (weight Y i k c) k.val

def active (i : Fin 20) (k : Fin 6) (j : Fin 20) : Finset Nat :=
  (range FactorData.roots[rootBlock i k]!.size).filter (enabled i k j · = true)

def bilinear (i : Fin 20) (k : Fin 6) (a b : Fin 20) (x y : ℝ) : ℝ :=
  ∑ f ∈ active i k a,∑ g ∈ active i k b, (RootExpansion.gramQ i k f g:ℝ) * mode (RootExpansion.deg i k f) x * mode (RootExpansion.deg i k g) y

theorem physical_bilinear (Y : Config) (i : Fin 20) (k : Fin 6) (a b : Fin 20) :
    (∑ c ∈ range FactorData.rootCols[rootBlock i k]!, weight Y i k c a * weight Y i k c b) =
      bilinear i k a b (normProduct Y i a) (normProduct Y i b) := by
  let A := FactorData.roots[rootBlock i k]!
  let weights := fun (f c : Nat) => (sdig 32 A[f]! c:ℝ)/2^28
  have fit (j : Fin 20) (c : Nat) :
      weight Y i k c j = ∑ f ∈ active i k j,weights f c * mode (RootExpansion.deg i k f) (normProduct Y i j) := by
    simp only [weight,feature,active,sum_filter,mul_ite,mul_zero,weights,A]
  simp_rw [fit,RootExpansion.exchange]
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  rw [RootExpansion.dot (mem_range.mp (mem_filter.mp hf).1) (mem_range.mp (mem_filter.mp hg).1)]

#print axioms physical_bilinear
end
end T20.Octa.EndpointRoot
