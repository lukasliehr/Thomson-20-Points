import T20.FaceNonedgePhysical
import T20.FaceLeaf0PhysicalGram
import T20.FaceLeaf0Sum
import T20.PairExclusion
namespace T20.FaceLeaf0
open Finset T20.Harmonic T20.Pair.Bern
noncomputable section

theorem nonedge_physical (Y : Config) (hy : admissible Y) (dom : Pair.Accounting.InMaskDomains mask Y)
    (h : Fin 190) (ne : classId h ≠ 0) :
    ∃ w : RowWeights, nonedgeValue h w / 2^36 ≤
      ‖Y (firstV h)-Y (secondV h)‖⁻¹ - 2*bandKernel Y Pair.Accounting.rowRank faceFactor (firstV h) (secondV h) := by
  let i := firstV h; let j := secondV h
  let t := dot3 (Y i) (Y j); let r := ‖Y i-Y j‖
  have lt : i < j := (Pair.endpoint_full h).1
  have d := dom i j lt
  have addr : (slot h).val = Pair.slot mask i j := (classes h).2.1.trans (by rw [(classes h).1]; rfl)
  have hp : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne lt.ne))
  have ch : r^2=2-2*t := by dsimp [r,t]; rw [norm_sub_sq_real,hy.2,hy.2,dot3_inner]; ring
  obtain ⟨w,wn,wt,hw⟩ := FaceNonedge.radial_rows (slot h) t r (by simpa only [addr] using d.1)
    (by simpa only [addr] using d.2) hp.le ch
  let W : RowWeights := ⟨w,wn,wt⟩
  refine ⟨W,?_⟩
  let g := fun l : Fin 7 => coeff h l
  let S := ∑ l : Fin 7, ((min 0 (g l):ℤ):ℝ)
  let M := fun a => ∑ l : Fin 7, (g l:ℝ)*(FaceNonedge.entry (slot h) a l:ℝ)
  have price : nonedgeValue h W = ((∑ a, w a*(M a + S))-12*2^26)/262144 := by
    rw [nonedgeValue,if_neg ne]
    have dg : (diagLoss h:ℝ) = 12*2^26-S := by
      unfold diagLoss; push_cast; rw [total_real]; dsimp only [S,g]; norm_num
    simp only [rowPrice,Int.cast_mul,dg]
    change ∑ a,w a*((M a-(12*2^26-S))/262144) = _
    simp only [← mul_div_assoc,← sum_div,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,wt,one_mul]; ring
  have base : g 0=2^28 := (grams h).1 0
  have p0 : numerator (0:Nat) r / r = r⁻¹ := by simp [numerator]
  have pn (l : Fin 6) : numerator l.succ r / r = -2*Harmonic.leg (l.val+1) t := by
    simp only [numerator,Fin.val_succ,Nat.succ_ne_zero,if_false,show 1-r^2/2=t by linarith]
    field_simp [hp.ne']
  have bound := hw g
  change ∑ a,w a*(M a + S) ≤ _ at bound
  rw [Fin.sum_univ_succ (fun l : Fin 7 => (g l:ℝ)*(2^26*(numerator l r/r)))] at bound
  simp only [base,Int.cast_pow,Int.cast_ofNat,Fin.val_zero,p0,pn] at bound
  let L := fun l : Fin 6 => Harmonic.leg (l.val+1) t
  let Z := fun l : Fin 6 => Harmonic.gram (faceFactor l) i j
  have amort := sum_le_sum (s:=univ) fun (l : Fin 6) _ => amortize_gram Y hy h l
  change ∑ l, ((g l.succ:ℝ)*(-2*L l)-2) ≤ ∑ l, Z l*2^28*(-2*L l) at amort
  let A := ∑ l : Fin 6, (g l.succ:ℝ)*(-2*L l)
  let B := ∑ l : Fin 6, Z l*L l
  have ar : A-12 ≤ (-2*(2:ℝ)^28)*B := by
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at amort
    dsimp only [A,B]; rw [mul_sum]
    convert amort using 1 <;> norm_num <;> exact sum_congr rfl fun l _ => by ring
  have ar2 : (∑ l : Fin 6, (g l.succ:ℝ)*(2^26*(-2*L l))) = 2^26*A := by
    dsimp only [A]; rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  change ∑ a,w a*(M a+S) ≤ 2^28*(2^26*r⁻¹) + ∑ l : Fin 6,(g l.succ:ℝ)*(2^26*(-2*L l)) at bound
  rw [ar2] at bound
  change nonedgeValue h W / 2^36 ≤ r⁻¹-2*B
  rw [price]; linarith only [bound,ar]
#print axioms nonedge_physical
end
end T20.FaceLeaf0
