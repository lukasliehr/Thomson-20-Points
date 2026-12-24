import T20.PairComplete
import T20.PairAccounting
import T20.PairBernComplete
import T20.PairUnitSound
import T20.ColumnChecks
namespace T20.Pair.Accounting
open Finset T20 T20.Harmonic T20.Pair T20.Routing

def InMaskDomains (mask : Nat) (Y : Config) : Prop := ∀ i j : Fin 20, i < j →
  let s := slot mask i.val j.val
  ((Bern.productBand s).1:ℝ) ≤ dot3 (Y i) (Y j) ∧ dot3 (Y i) (Y j) ≤ ((Bern.productBand s).2:ℝ)

abbrev InDomains (x : GraphInput) (Y : Config) := InMaskDomains x.mask Y

private theorem correction_eq (a b c d e f : ℤ) :
    ∑ k : Fin 7, min 0 (weights a b c d e f k) = correction a b c d e f := by
  norm_num [weights,correction,Fin.sum_univ_succ]; ring

def graphWeights (x : GraphInput) (i j : Fin 20) := weights
  (actualGram x 0 i j) (actualGram x 1 i j) (actualGram x 2 i j)
  (actualGram x 3 i j) (actualGram x 4 i j) (actualGram x 5 i j)

private theorem successorWeight (x : GraphInput) (i j : Fin 20) (l : Fin 6) :
    graphWeights x i j l.succ = actualGram x l i j := by fin_cases l <;> rfl

private theorem kernel_columns (x : GraphInput) (Y : Config) (i j : Fin 20) (r : ℝ) (hr : 0<r)
    (ch : r^2=2-2*dot3 (Y i) (Y j)) :
    (∑ l : Fin 7, (graphWeights x i j l:ℝ)*(2^26*(Bern.numerator l r/r))) =
      2^56*(r⁻¹-2*bandKernel Y rowRank (factor x) i j) := by
  let t := dot3 (Y i) (Y j)
  have harg : 1-r^2/2=t := by dsimp [t]; linarith
  have base : Bern.numerator 0 r/r = r⁻¹ := by simp [Bern.numerator]
  have part (l : Fin 6) : Bern.numerator l.succ r/r = -2*leg (l.val+1) t := by
    simp only [Bern.numerator,Fin.val_succ,Nat.succ_ne_zero,if_false,harg]
    field_simp [hr.ne']
  have place (l : Fin 6) : (actualGram x l i j:ℝ)*(2^26*(-2*leg (l.val+1) t)) =
      (-2*(2:ℝ)^56)*(T20.Harmonic.gram (factor x l) i j * leg (l.val+1) t) := by rw [gram_real]; ring
  rw [Fin.sum_univ_succ]
  simp only [show graphWeights x i j 0 = (2:ℤ)^30 by rfl,Int.cast_pow,Int.cast_ofNat,Fin.val_zero,base,successorWeight,part,place,← mul_sum]
  unfold bandKernel; dsimp [t]; ring

theorem price_checked (x : GraphInput) (Y : Config) (hy : admissible Y) (dom : InDomains x Y)
    (fr : framing x = true) (hp : ∀ k < 190, paid x (tables x.depth) k = true)
    (i j : Fin 20) (ij : i < j) : (fee x (rankOf i.val j.val):ℝ)/2^56 ≤
      ‖Y i-Y j‖⁻¹ - 2*bandKernel Y rowRank (factor x) i j := by
  let k := rankOf i.val j.val
  let s := slot x.mask i.val j.val
  let z := fee x k
  have hrank := endpoint_order i j ij
  have hx := hp k (rank_bound i j ij)
  unfold paid at hx
  change (slot x.mask (firstLabel k) (secondLabel k)<12 &&
    pairUnit x.payload x.width (firstLabel k) (secondLabel k) (14*(1 <<< x.depth)) (tables x.depth)
      (slot x.mask (firstLabel k) (secondLabel k)) z) = true at hx
  change firstLabel k = i.val ∧ secondLabel k = j.val at hrank
  rw [hrank.1,hrank.2] at hx
  have hparts := Bool.and_eq_true_iff.mp hx
  have hs : s<12 := of_decide_eq_true hparts.1
  let typ : Fin 12 := ⟨s,hs⟩
  have frame : 2≤x.depth ∧ x.depth≤6 ∧ 8≤x.width ∧ x.width≤15 ∧ x.payload < (1 <<< (500*(1+x.width))) ∧ x.fees < (1 <<< (190*64)) := by simpa [framing,and_assoc] using fr
  have unit := pairUnit_lower x.payload x.width i.val j.val (14*2^x.depth) s (tables x.depth) z
    (by simpa only [selected] using selected_ok x.depth frame.1 frame.2.1 s hs) (fee_bound x.fees k)
    (by simpa only [Nat.one_shiftLeft] using hparts.2)
  have tableRows : ∀ q<14*2^x.depth, z ≤ linearValue (selected (tables x.depth) s) (graphWeights x i j)
      (∑ l : Fin 7, min 0 (graphWeights x i j l)) q := by
    unfold graphWeights; rw [correction_eq]; exact unit
  let r := ‖Y i-Y j‖
  have hr : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ij.ne (hy.1 e))
  have ch : r^2=2-2*dot3 (Y i) (Y j) := by dsimp [r]; rw [norm_sub_sq_real,hy.2 i,hy.2 j,dot3_inner]; ring
  have H := Bern.physical_bound x.depth typ frame.1 frame.2.1 (dot3 (Y i) (Y j)) r
    (dom i j ij).1 (dom i j ij).2 hr.le ch (graphWeights x i j) z tableRows
  rw [kernel_columns x Y i j r hr ch] at H
  apply (div_le_iff₀ (by norm_num : 0<(2:ℝ)^56)).mpr
  simpa only [mul_comm (2^56:ℝ)] using H

theorem checked_energy (x : GraphInput) (Y : Config) (hy : admissible Y) (dom : InDomains x Y)
    (fr : framing x = true) (ht : totalOK x = true) (hp : ∀ k < 190, paid x (tables x.depth) k = true) :
    150881568334/(10:ℝ)^9 < energy Y := by
  let price : Fin 20 → Fin 20 → ℝ := fun i j => (fee x (rankOf i.val j.val):ℝ)/(2:ℝ)^56
  have h := subtract_kernels Y hy rowRank (factor x) price (price_checked x Y hy dom fr hp)
  have e : pairs price = ((∑ k ∈ range 190, fee x k : ℤ):ℝ)/2^56 := by
    change pairs (fun i j => (fee x (rankOf i.val j.val):ℝ)/2^56) = _
    rw [pairs_rank (fun q => (fee x q:ℝ)/2^56), ← sum_div]; push_cast; rfl
  rw [trace_real,e] at h
  have hz : 150881568334*(2:ℝ)^56 < (((∑ k ∈ range 190, fee x k : ℤ):ℝ) - (2:ℝ)^26*(scalarTrace x:ℝ))*(10:ℝ)^9 := by
    exact_mod_cast (show 150881568334*(2:ℤ)^56 < ((∑ k ∈ range 190, fee x k)-2^26*scalarTrace x)*10^9 from total_strict x ht)
  norm_num at h hz ⊢; linarith

theorem routed_pair_excluded (b : Book) (i : Nat) (h : RowClaim tables b i)
    (route : bytes b.entry.block.routes i 1 = 0) (Y : Config) (hy : admissible Y)
    (dom : InDomains (inputAt b i) Y) : 150881568334/(10:ℝ)^9 < energy Y :=
  let q := h route
  checked_energy (inputAt b i) Y hy dom q.1 q.2.1 q.2.2
#print axioms routed_pair_excluded
end T20.Pair.Accounting

namespace T20.Pair
open T20.Routing

/-- Every record on the pair route excludes a configuration realizing its slot intervals. -/
theorem c16_excludes (b : Book) (hb : b ∈ books) (i : Nat) (hi : i < b.entry.block.size)
    (route : bytes b.entry.block.routes i 1 = 0) (Y : Config) (hy : admissible Y)
    (dom : Accounting.InDomains (inputAt b i) Y) : 150881568334/(10:ℝ)^9 < energy Y :=
  Accounting.routed_pair_excluded b i (all_pair_checks b hb i hi) route Y hy dom

/-- The same exclusion through the C19 archive address. -/
theorem c19_pair_excludes (a : Addressed) (ha : a ∈ addressed) (i : Nat) (hi : i < a.block.size)
    (route : bytes a.block.routes i 1 = 0) (Y : Config) (hy : admissible Y)
    (dom : Accounting.InMaskDomains (bytes a.block.masks (80*i) 80) Y) :
    150881568334/(10:ℝ)^9 < energy Y := by
  rw [← same_addressed] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact c16_excludes b hb i hi route Y hy dom

#print axioms c16_excludes
#print axioms c19_pair_excludes
end T20.Pair
