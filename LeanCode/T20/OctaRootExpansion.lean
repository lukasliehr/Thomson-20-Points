import T20.OctaRootGram
import T20.OctaPairExpansion

namespace T20.Octa.RootExpansion
open Finset FactorDot Marked PairExpansion TerminalChebyshev
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem block_valid : ∀ (i : Fin 20) (k : Fin 6), rootBlock i k < 18 := by decide +kernel
def blockId (i : Fin 20) (k : Fin 6) : Fin 18 := ⟨rootBlock i k,block_valid i k⟩
def code (i : Fin 20) (k : Fin 6) (f : Nat) := Routing.bytes FactorData.rootFeatures[6*i.val+k.val]! f 1
def enabled (i : Fin 20) (k : Fin 6) (j : Fin 20) (f : Nat) :=
  if code i k f = 20 then decide (i=j) else code i k f %32 == j.val
def deg (i : Fin 20) (k : Fin 6) (f : Nat) := code i k f/32
def active (i : Fin 20) (k : Fin 6) (j : Fin 20) : Finset Nat :=
  (range FactorData.roots[rootBlock i k]!.size).filter (enabled i k j · = true)

def gramQ (i : Fin 20) (k : Fin 6) (f g : Nat) : ℚ :=
  (proposed (RootGram.matrices (blockId i k)) f g:ℚ)/2^56

theorem feature_on (Y : Config) (i : Fin 20) (k : Fin 6) (j : Fin 20) (f : Nat) :
    rootFeature Y i k j f = if enabled i k j f then mode (deg i k f) (normProduct Y i j) else 0 := by
  change (if code i k f = 20 then (if i=j then 1 else 0) else
    if code i k f%32=j.val then mode (code i k f/32) (normProduct Y i j) else 0) = _
  by_cases h : code i k f=20
  · simp only [enabled,deg,h,if_true,Nat.reduceDiv,decide_eq_true_eq,mode,Nat.cast_zero,Polynomial.Chebyshev.T_zero,Polynomial.eval_one]
  · simp only [enabled,deg,if_neg h,beq_iff_eq]

theorem dot {i : Fin 20} {k : Fin 6} {f g : Nat}
    (hf : f<FactorData.roots[rootBlock i k]!.size) (hg : g<FactorData.roots[rootBlock i k]!.size) :
    (gramQ i k f g:ℝ) = ∑ c ∈ range FactorData.rootCols[rootBlock i k]!,
      ((sdig 32 (FactorData.roots[rootBlock i k]!)[f]! c:ℝ)/2^28) *
      ((sdig 32 (FactorData.roots[rootBlock i k]!)[g]! c:ℝ)/2^28) := by
  have eq := RootGram.exactGram (blockId i k) f g hf hg
  rw [show (gramQ i k f g:ℝ) = (proposed (RootGram.matrices (blockId i k)) f g:ℝ)/2^56 by norm_num [gramQ],eq]
  simp only [Int.cast_sum,Int.cast_mul,sum_div,blockId]
  exact sum_congr rfl fun c _ => by ring

theorem exchange (B F G : Finset Nat) (a : Nat → Nat → ℝ) (u v : Nat → ℝ) :
    (∑ c ∈ B,(∑ f ∈ F,a f c*u f)*(∑ g ∈ G,a g c*v g)) =
    ∑ f ∈ F,∑ g ∈ G,(∑ c ∈ B,a f c*a g c)*u f*v g := by
  calc
    _ = ∑ c ∈ B, ∑ f ∈ F, ∑ g ∈ G, (a f c*u f)*(a g c*v g) :=
      sum_congr rfl fun _ _ => sum_mul_sum _ _ _ _
    _ = ∑ f ∈ F, ∑ c ∈ B, ∑ g ∈ G, (a f c*u f)*(a g c*v g) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro f _
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      simp only [sum_mul]
      exact sum_congr rfl fun _ _ => by ring

def bilinear (i : Fin 20) (k : Fin 6) (a b : Fin 20) (x y : ℝ) : ℝ :=
  ∑ f ∈ active i k a,∑ g ∈ active i k b, (gramQ i k f g:ℝ) * mode (deg i k f) x * mode (deg i k g) y

theorem physical_bilinear (Y : Config) (i : Fin 20) (k : Fin 6) (a b : Fin 20) :
    (∑ c ∈ range FactorData.rootCols[rootBlock i k]!, rootWeight Y i k c a * rootWeight Y i k c b) =
      bilinear i k a b (normProduct Y i a) (normProduct Y i b) := by
  let A := FactorData.roots[rootBlock i k]!
  let weights := fun (f c : Nat) => (sdig 32 A[f]! c:ℝ)/2^28
  have fit (j : Fin 20) (c : Nat) :
      rootWeight Y i k c j = ∑ f ∈ active i k j,weights f c * mode (deg i k f) (normProduct Y i j) := by
    simp only [rootWeight,feature_on,active,sum_filter,mul_ite,mul_zero,weights,A]
  simp_rw [fit,exchange]
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  rw [dot (mem_range.mp (mem_filter.mp hf).1) (mem_range.mp (mem_filter.mp hg).1)]

#print axioms physical_bilinear
end
end T20.Octa.RootExpansion
