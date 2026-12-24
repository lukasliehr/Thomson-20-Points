import T20.OctaComparison
import T20.OctaFactorData
import T20.TerminalRooted
import T20.SepBernGram
import T20.SepLeg1
import T20.SepLeg2
import T20.SepLeg3
import T20.SepLeg4
import T20.SepLeg5
import T20.SepLeg6
import T20.SepLeg7
import T20.SepLeg8
import T20.SepLeg9
import T20.SepLeg10
import T20.SepLeg11
import T20.SepLeg12
namespace T20.Octa
open TerminalDomain CaseGeometry TerminalChebyshev Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def normProduct (Y : Config) (i j : Fin 20) : ℝ :=
  normCoord (min i j) (max i j) (product Y i j)

def sdig (w p i : Nat) : ℤ := (((p >>> (w*i)) &&& (2^w-1) : Nat):ℤ) - (2^(w-1):ℤ)

def rootBlock (i : Fin 20) (k : Fin 6) := FactorData.rootId[6*i.val+k.val]!

def rootFeature (Y : Config) (i : Fin 20) (k : Fin 6) (j : Fin 20) (f : Nat) : ℝ :=
  let code := Routing.bytes FactorData.rootFeatures[6*i.val+k.val]! f 1
  if code = 20 then (if i=j then 1 else 0) else
  if code%32=j.val then mode (code/32) (normProduct Y i j) else 0

def rootWeight (Y : Config) (i : Fin 20) (k : Fin 6) (c : Nat) (j : Fin 20) : ℝ :=
  let A := FactorData.roots[rootBlock i k]!
  ∑ f ∈ range A.size, (sdig 32 A[f]! c:ℝ)/2^28 * rootFeature Y i k j f

def rootContribution (Y : Config) : ℝ :=
  ∑ i : Fin 20, ∑ k : Fin 6, ∑ c ∈ range FactorData.rootCols[rootBlock i k]!,
    ∑ a : Fin 20, ∑ b : Fin 20, (rootWeight Y i k c a * rootWeight Y i k c b) *
      TerminalRooted.circle (product Y i a) (product Y i b) (product Y a b) k.val

theorem root_nonneg {Y : Config} (hy : admissible Y) : 0 ≤ rootContribution Y :=
  sum_nonneg fun i _ => sum_nonneg fun k _ => sum_nonneg fun c _ =>
    TerminalRooted.physical_column univ (Y i) (hy.2 i) Y hy.2 (rootWeight Y i k c) k.val

open Rank.Zonal in
def zFormula : Fin 12 → Formula := ![leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg8, leg9, leg10, leg11, leg12]

private theorem zCertified (k : Fin 12) : (zFormula k).certified = true := by
  fin_cases k
  · exact Rank.Zonal.leg1_ok
  · exact Rank.Zonal.leg2_ok
  · exact Rank.Zonal.leg3_ok
  · exact Rank.Zonal.leg4_ok
  · exact Rank.Zonal.leg5_ok
  · exact Rank.Zonal.leg6_ok
  · exact Rank.Zonal.leg7_ok
  · exact Rank.Zonal.leg8_ok
  · exact Rank.Zonal.leg9_ok
  · exact Rank.Zonal.leg10_ok
  · exact Rank.Zonal.leg11_ok
  · exact Rank.Zonal.leg12_ok

def zonalWeight (k : Fin 12) (c i : Fin 20) : ℝ :=
  (sdig 64 (FactorData.zonalRows[k.val]!)[i.val]! c.val:ℝ)/2^46

def zonalContribution (Y : Config) : ℝ :=
  ∑ k : Fin 12, ∑ c : Fin 20, ∑ i : Fin 20, ∑ j : Fin 20,
    zonalWeight k c i * zonalWeight k c j * (zFormula k).val (product Y i j)

theorem zonal_nonneg {Y : Config} (hy : admissible Y) : 0 ≤ zonalContribution Y :=
  sum_nonneg fun k _ => sum_nonneg fun c _ => (zFormula k).psd (zCertified k) hy (zonalWeight k c)

def edgeFit (r : Fin 96) := FactorData.edgeForms[r.val]!
def sourceEdgeLabels (r : Fin 96) : Fin 20 × Fin 20 × Fin 20 × Fin 20 :=
  let e := edgeFit r
  (Fin.ofNat 20 e.1,Fin.ofNat 20 e.2.1,Fin.ofNat 20 e.2.2.1,Fin.ofNat 20 e.2.2.2.1)

def edgeWeight (r : Fin 96) (x : ℝ) : ℝ :=
  let p := (edgeFit r).2.2.2.2
  ∑ c ∈ range p.2.1, (∑ f ∈ range p.1, (sdig 64 p.2.2 (p.2.1*f+c):ℝ)/2^43 * mode f x)^2

def edgeTerm (Y : Config) (r : Fin 96) : ℝ :=
  let (i,j,k,l) := sourceEdgeLabels r
  edgeWeight r (normProduct Y i j) * (TwoFace.phi (1/3) (1/16) (product Y i j) (product Y i k) (product Y j k) +
    TwoFace.phi (1/3) (1/16) (product Y i j) (product Y i l) (product Y j l))

private theorem geometry : ∀ r : Fin 96, let (i,j,k,l) := sourceEdgeLabels r
    k ≠ l ∧ triangle mask5 i j k ∧ triangle mask5 i j l := by decide +kernel

private theorem edgeLimits : ∀ i j : Fin 20, adjacent mask5 i j = true →
    i ≠ j ∧ (34201/125000:ℚ) ≤ (hullBand mask5 i j).1 ∧ (hullBand mask5 i j).2 ≤ (778/1000:ℚ) := by decide +kernel

private theorem edgeBounds {Y : Config} (h : Hull mask5 Y) {i j : Fin 20} (e : adjacent mask5 i j = true) :
    34201/125000 ≤ product Y i j ∧ product Y i j ≤ 0.778 := by
  obtain ⟨hne,hl,hu⟩ := edgeLimits i j e
  obtain ⟨a,b⟩ := hullBand_sound h i j hne
  have lo : ((34201/125000:ℚ):ℝ) ≤ ((hullBand mask5 i j).1:ℝ) := (Rat.cast_le (K:=ℝ)).mpr hl
  have hi : ((hullBand mask5 i j).2:ℝ) ≤ ((778/1000:ℚ):ℝ) := (Rat.cast_le (K:=ℝ)).mpr hu
  norm_num at lo hi ⊢
  exact ⟨lo.trans a,b.trans hi⟩

theorem edge_nonneg {Y : Config} (h : Hull mask5 Y) (r : Fin 96) : 0 ≤ edgeTerm Y r := by
  generalize he : sourceEdgeLabels r = e
  rcases e with ⟨i',j',k',l'⟩
  have g := geometry r
  rw [he] at g
  obtain ⟨hne,t,s⟩ := g
  have ab := edgeBounds h t.2.2.2.1
  have ik := edgeBounds h ((h.symmetric _ _).trans t.2.2.2.2.2)
  have il := edgeBounds h ((h.symmetric _ _).trans s.2.2.2.2.2)
  have jk := edgeBounds h t.2.2.2.2.1
  have jl := edgeBounds h s.2.2.2.2.1
  unfold edgeTerm
  rw [he]
  apply TwoFace.weighted_pair (ab.2.trans (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _)
    (h.opposite _ _ _ _ hne t s)
    (TwoFace.base _ _ _ ik.1 ik.2 jk.1 jk.2) (TwoFace.base _ _ _ il.1 il.2 jl.1 jl.2)

theorem support798 {Y : Config} (h : Hull mask5 Y) {i j k : Fin 20} (face : triangle mask5 i j k) :
    0 ≤ supportPoly (product Y j k) (product Y i k) (product Y i j) 0.798 := by
  have ab := edgeBounds h face.2.2.2.1
  have ac := edgeBounds h ((h.symmetric _ _).trans face.2.2.2.2.2)
  have bc := edgeBounds h face.2.2.2.2.1
  have w := mul_nonneg (mul_nonneg (sub_nonneg.mpr (bc.2.trans (by norm_num : (0.778:ℝ) ≤ 1)))
    (sub_nonneg.mpr (ac.2.trans (by norm_num : (0.778:ℝ) ≤ 1)))) (sub_nonneg.mpr (ab.2.trans (by norm_num : (0.778:ℝ) ≤ 1)))
  have hf := h.supportNonnegative _ _ _ face
  unfold supportPoly at hf ⊢
  norm_num at hf ⊢
  nlinarith only [hf,w]

#print axioms root_nonneg
#print axioms zonal_nonneg
#print axioms edge_nonneg
#print axioms support798
end
end T20.Octa
