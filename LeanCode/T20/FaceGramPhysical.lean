import T20.FaceQueuePricePhysical
import T20.PairExclusion
import T20.FaceQueueReal
import T20.FaceLeaf0PhysicalGram
namespace T20.FaceQueue.Prices
open Finset T20.Harmonic T20.Pair.Accounting
noncomputable section
def factor (u d : Nat) (l : Fin 6) (a : Fin (rowRank l)) (i : Fin 20) : ℝ := (trueX u d (20*(rowOff l+a.val)+i.val):ℝ)/2^21
def coeff (u d h : Nat) (k : Fin 6) := grad u d (Pair.firstLabel h) (Pair.secondLabel h) (rowRank k) (rowOff k)

private theorem trueX_eq (u d i : Nat) : trueX u d i=Pair.rawField u (d+1) i*(2:ℤ)^(21-d) := by
  simp only [trueX,sig,limb,Pair.rawField,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat,show d+2-1=d+1 by omega]
private theorem dot (u d i j n o : Nat) : Pair.dotRows u (d+1) i j n o =
    ∑ a ∈ range n, Pair.rawField u (d+1) (20*(o+a)+i) * Pair.rawField u (d+1) (20*(o+a)+j) := by
  induction n generalizing o with
  | zero => simp [Pair.dotRows]
  | succ n ih =>
    rw [Pair.dotRows,ih,sum_range_succ']; simp only [Nat.add_zero]
    simp_rw [show ∀ a,o+1+a=o+(a+1) by omega]; exact add_comm ..
theorem gram_floor (u d : Nat) (h : Fin 190) (k : Fin 6) :
    let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
    (coeff u d h k:ℝ) ≤ gram (factor u d k) i j * 2^28 ∧ gram (factor u d k) i j * 2^28 < (coeff u d h k:ℝ)+1 := by
  let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
  let raw := Pair.dotRows u (d+1) i.val j.val (rowRank k) (rowOff k) * (2:ℤ)^(2*(21-d))
  have value : gram (factor u d k) i j*2^28=(raw:ℝ)/16384 := by
    unfold raw; rw [dot,gram]; unfold factor; rw [Fin.sum_univ_eq_sum_range (fun a => (trueX u d (20*(rowOff k+a)+i.val):ℝ)/2^21 * ((trueX u d (20*(rowOff k+a)+j.val):ℝ)/2^21)) (rowRank k)]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,sum_mul,sum_div,trueX_eq,two_mul,pow_add]
    apply sum_congr rfl; intro a _; push_cast; ring
  have rounded : coeff u d h k = raw/16384 := by
    simp only [coeff,grad,raw,Int.shiftLeft_eq,one_mul]; rfl
  change (coeff u d h k:ℝ) ≤ gram (factor u d k) i j*2^28 ∧ gram (factor u d k) i j*2^28 < (coeff u d h k:ℝ)+1
  rw [value,rounded]
  have lo := Int.ediv_mul_le raw (by decide : (16384:Int)≠0)
  have hi : raw<(raw/16384+1)*16384 := by omega
  exact ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast lo),(div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast hi)⟩

theorem amortize (Y : Config) (hy : admissible Y) (u d : Nat) (h : Fin 190) (l : Fin 6) :
    let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
    let L := leg (l.val+1) (dot3 (Y i) (Y j))
    (coeff u d h l:ℝ)*(-2*L)-2 ≤ gram (factor u d l) i j*2^28*(-2*L) := by
  have bound := (abs_le.mp (leg_abs hy (FaceLeaf0.firstV h) (FaceLeaf0.secondV h) (l.val+1) (by omega))).2
  have g := gram_floor u d h l
  have useful := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr g.1)
  dsimp only at g ⊢
  nlinarith only [useful,g.2]

theorem W_decode (u d h : Nat) (l : Fin 6) : W u d h l.succ = 4*coeff u d h l := by fin_cases l <;> rfl

theorem physical_fee (Y : Config) (hy : admissible Y) (mask u d w : Nat) (dom : InMaskDomains mask Y) (h : Fin 190)
    (s : Fin 12) (hs : Pair.slot mask (Pair.firstLabel h) (Pair.secondLabel h)=s.val) (hn : s.val≠0)
    (ok : checkPair mask u d w h=true) :
    let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
    (signed64 (Routing.bytes w (8*(2+h.val)) 8):ℝ)/2^36 ≤ ‖Y i-Y j‖⁻¹-2*bandKernel Y rowRank (factor u d) i j := by
  let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
  let t := dot3 (Y i) (Y j); let r := ‖Y i-Y j‖
  have hp : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne (show i<j from (Pair.endpoint_full h).1).ne))
  have ch : r^2=2-2*t := by dsimp [r,t]; rw [norm_sub_sq_real,hy.2,hy.2,dot3_inner]; ring
  have p := dom i j (Pair.endpoint_full h).1
  change _ ≤ t ∧ t ≤ _ at p
  have hs' : Pair.slot mask i.val j.val=s.val := hs
  rw [hs'] at p
  have z := physical_radial mask u d w h s hs hn ok t r p.1 p.2 hp.le ch
  let L (l : Fin 6) := leg (l.val+1) t
  let Z (l : Fin 6) := gram (factor u d l) i j
  have amort := sum_le_sum (s:=univ) fun (l : Fin 6) _ => amortize Y hy u d h l
  change ∑ l, ((coeff u d h l:ℝ)*(-2*L l)-2) ≤ ∑ l, Z l*2^28*(-2*L l) at amort
  let A := ∑ l : Fin 6, (coeff u d h l:ℝ)*(-2*L l)
  let B := ∑ l : Fin 6, Z l*L l
  have ar : A-12 ≤ (-2*(2:ℝ)^28)*B := by
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at amort
    dsimp only [A,B]; rw [mul_sum]
    convert amort using 1 <;> norm_num <;> exact sum_congr rfl fun l _ => by ring
  have p0 : Pair.Bern.numerator 0 r/r=r⁻¹ := by simp [Pair.Bern.numerator]
  have pn (l : Fin 6) : Pair.Bern.numerator l.succ.val r/r=-2*L l := by
    unfold Pair.Bern.numerator; simp only [Fin.val_succ,Nat.succ_ne_zero,if_false]
    have et : 1-r^2/2=t := by linarith only [ch]
    rw [et]; dsimp [L]; field_simp
  have A4 : (∑ l : Fin 6,(4*(coeff u d h l:ℝ))*(2^26*(-2*L l)))=4*2^26*A := by
    dsimp [A]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [Fin.sum_univ_succ] at z
  simp only [show W u d h 0=(2:ℤ)^30 from rfl,W_decode,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Fin.val_zero,p0,pn,A4,
    target,Int.cast_add] at z
  change _ ≤ r⁻¹-2*B
  linarith only [z,ar]
#print axioms physical_fee
end
end T20.FaceQueue.Prices
