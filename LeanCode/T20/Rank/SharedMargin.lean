import T20.Rank.TileComplete
import T20.Rank.BandAll
import T20.GeometryPoleTwoResult
namespace T20.Rank.Shares
open CaseGeometry Finset Faces
noncomputable section
def credit (r : Fin 1169) := (marginWord r 38 - 10368502425020)/36
def target (r : Fin 1169) (f : Fin 36) := marginWord r f - credit r

theorem split_surplus (w : ℤ) (ok : 150881568334*2^36 < w*10^9) :
    0 ≤ (w-10368502425020)/36 ∧ 150881568334*2^36 < (w-36*((w-10368502425020)/36))*10^9 := by
  norm_num at ok ⊢
  omega

private theorem force_nat {α} (z : ℕ) (k : Nat → α) : CAP.frcN z k=k z := rfl
private theorem sum_eq (f : Nat → ℤ) (n : Nat) : FacePilot.total f n = ∑ i ∈ range n,f i := by
  induction n with | zero => simp [FacePilot.total] | succ n ih => rw [FacePilot.total,ih,sum_range_succ]

theorem shared_margin (r : Fin 1169) (ok : marginsPass r=true) :
    150881568334/(10:ℝ)^9 <
      (-(∑ k ∈ range 500,(matrixWord r k:ℝ)^2)/64 -
        (∑ i ∈ range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048) +
        (∑ h ∈ range 190,(fee (pricesFor r) h:ℝ)) + (∑ f ∈ range 36,(marginWord r f:ℝ)) - 36*(credit r:ℝ))/2^36 := by
  simp only [marginsPass,force_nat,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tr,ang⟩,total⟩,paid⟩ := ok
  change marginWord r 36= -FacePilot.total (fun k => matrixWord r k*matrixWord r k) 500/64 at tr
  change marginWord r 37= -FacePilot.total (fun i => FaceLeaf0.angleCost (matrixWord r (500+i))) 20 at ang
  change marginWord r 36+marginWord r 37+FacePilot.total (fee (pricesFor r)) 190+FacePilot.total (marginWord r) 36 = marginWord r 38 at total
  change 150881568334*2^36 < marginWord r 38*10^9 at paid
  have t := Int.ediv_mul_le (-(FacePilot.total (fun k => matrixWord r k*matrixWord r k) 500)) (by decide : (64:ℤ)≠0)
  rw [← tr,sum_eq] at t
  have trace : (marginWord r 36:ℝ)*64 ≤ -(∑ k ∈ range 500,(matrixWord r k:ℝ)^2) := by
    exact_mod_cast (show marginWord r 36*64 ≤ -(∑ k ∈ range 500,(matrixWord r k)^2) from by simpa [sq] using t)
  have angle : (marginWord r 37:ℝ) ≤ -(∑ i ∈ range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048) := by
    rw [ang,sum_eq,Int.cast_neg,Int.cast_sum]
    exact neg_le_neg (sum_le_sum fun i _ => FaceLeaf0.angle_rounding _)
  rw [sum_eq,sum_eq] at total
  have sumid : (marginWord r 36:ℝ)+marginWord r 37+ (∑ h ∈ range 190,(fee (pricesFor r) h:ℝ)) + (∑ f ∈ range 36,(marginWord r f:ℝ)) = marginWord r 38 := by exact_mod_cast total
  have strict : 150881568334*(2:ℝ)^36 < ((marginWord r 38:ℝ)-36*(credit r:ℝ))*10^9 := by
    unfold credit
    exact_mod_cast (split_surplus (marginWord r 38) paid).2
  linarith only [strict,sumid,trace,angle]

theorem cost (r : Fin 1169) (Y : Config) (hy : admissible Y) (h : Hull (maskFor r) Y)
    (bands : coversBands r Y) (T D : Edge → ℝ) (pos : ∀ e,0≤D e)
    (terms : ∀ f : Fin 36,(target r f:ℝ)/2^36 ≤ localPrice r Y T D f) :
    150881568334/(10:ℝ)^9 < energy Y := by
  have b := inside_charge r (all_nonedge_checks r) Y hy bands
  have q := shared_margin r (all_margins r)
  have w := Finset.sum_le_sum (s:=univ) (fun f _ => terms f)
  rw [faceSum,←Finset.sum_div] at w
  have cor := correction (graphId (fileFor r)) Y h (anglePrice r) T D pos
  have eq : (∑ i : Label,anglePrice r i*(2*Real.pi)) =
      (∑ i∈range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048)/2^36 := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    exact sum_congr rfl fun i _ => by unfold anglePrice;ring
  rw [eq] at cor
  rw [← Fin.sum_univ_eq_sum_range (fun k => (fee (pricesFor r) k:ℝ)),
    ← Fin.sum_univ_eq_sum_range (fun k => (marginWord r k:ℝ))] at q
  have total_fee : (∑ f : Fin 36, (target r f:ℝ)) =
      (∑ f : Fin 36, (marginWord r f:ℝ)) - 36*(credit r:ℝ) := by
    simp only [target,Int.cast_sub,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [total_fee] at w
  linarith only [cor,b,q,w]

#print axioms split_surplus
#print axioms cost
end
end T20.Rank.Shares
