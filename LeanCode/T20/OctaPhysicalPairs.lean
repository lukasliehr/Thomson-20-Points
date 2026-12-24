import T20.OctaZonalCore
import T20.OctaTrace
import T20.OctaDiagKernel
namespace T20.Octa.Accounting
open CaseGeometry TerminalDomain TerminalRooted TerminalMinorant EndpointRoot PairExpansion Marked Finset
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem circle_sym (u v w : ℝ) (n : Nat) : circle u v w n = circle v u w n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [circle,mul_comm]
  | more n h₀ h₁ => rw [circle,circle,h₀,h₁];ring

theorem root_sym (Y : Config) (i a b : Fin 20) : root Y (i,a,b) = root Y (i,b,a) := by
  simp only [root]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro c _
  rw [circle_sym]
  simp only [product,real_inner_comm (Y a) (Y b),mul_comm (EndpointRoot.weight Y i k c a) (EndpointRoot.weight Y i k c b)]

private theorem root_linear {Y : Config} (hy : admissible Y) (i j : Fin 20) :
    root Y (i,i,j) = bilinear i 0 i j (normProduct Y i i) (normProduct Y i j) := by
  have tt : product Y i i = 1 := by simp [product,real_inner_self_eq_norm_sq,hy.2]
  simp only [root,tt]
  rw [sum_eq_single 0]
  · simpa only [Fin.val_zero,circle,mul_one] using EndpointRoot.physical_bilinear Y i 0 i j
  · intro k _ hk
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k.val≠0 by exact fun h => hk (Fin.ext h))
    simp [hn,circle_zero_root]
  · simp

private theorem root_diagonal {Y : Config} (hy : admissible Y) (i j : Fin 20) :
    root Y (i,j,j) = ∑ k : Fin 6,(1-(product Y i j)^2)^k.val *
      bilinear i k j j (normProduct Y i j) (normProduct Y i j) := by
  simp only [root,show product Y j j=1 by simp [product,real_inner_self_eq_norm_sq,hy.2],circle_diagonal]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul,EndpointRoot.physical_bilinear,mul_comm]

def DiagonalsOK (i j : Fin 20) := (∀ k : Fin 6, diagTest i j k = true) ∧ linTest i j = true
instance (i j : Fin 20) : Decidable (DiagonalsOK i j) := inferInstanceAs (Decidable (_ ∧ _))

private theorem finRange {n : Nat} [NeZero n] (f : Fin n → ℝ) :
    (∑ k : Fin n,f k) = ∑ k ∈ range n,f (Fin.ofNat n k) := by
  simpa using Fin.sum_univ_eq_sum_range (fun j => f (Fin.ofNat n j)) n

private theorem root_pair_side {Y : Config} (hy : admissible Y) (a b : Fin 20) (ab : a<b) (i j : Fin 20)
    (hp : normProduct Y i j = normCoord a b (product Y a b))
    (hv : product Y i j = product Y a b) (cert : DiagonalsOK i j) :
    ev (normCoord a b (product Y a b)) (diagonals a b i j) = 2*root Y (i,i,j) + root Y (i,j,j) := by
  let x := normCoord a b (product Y a b)
  change normProduct Y i j = x at hp
  have lin := agree_sound cert.2 x
  rw [ev_scale,EndpointRoot.product_linear i j x (normProduct Y i i),←hp,←root_linear hy] at lin
  rw [hp] at lin
  norm_num only [Rat.cast_ofNat] at lin
  rw [diagonals,ev_plus,ev_total]
  change _ + _ = _
  apply congrArg₂ (·+·) lin
  rw [root_diagonal hy,finRange]
  apply sum_congr rfl
  intro n hn
  let k : Fin 6 := ⟨n,mem_range.mp hn⟩
  have hg := agree_sound (cert.1 k) x
  rw [product_diag] at hg
  have hk : Fin.ofNat 6 n=k := Fin.ext (Nat.mod_eq_of_lt (mem_range.mp hn))
  change ev x (times (powP (PairExpansion.radial a b) n) (diag i j n)) =
    (1-product Y i j^2)^(Fin.ofNat 6 n).val * bilinear i (Fin.ofNat 6 n) j j (normProduct Y i j) (normProduct Y i j)
  rw [hk,ev_times,ev_powP,hp,hv]
  change _ * ev x (diag i j k.val) = _
  rw [hg]
  congr 2
  dsimp only [x,k]
  rw [PairExpansion.radial,ev_plus,ev_scale,ev_times,physical_eval _ _ ab]
  simp [ev,pow_two,sub_eq_add_neg]

def zeroWord (i j : Fin 20) (k : Nat) := ShareData.ids[20*pairIndex i j+k]!
private theorem selfWords : ∀ i j : Fin 20, i<j → zeroWord i j i=0 ∧ zeroWord i j j=0 := by decide +kernel
private theorem vectorZero : agree (total (fun n =>
    scale ((sdig 64 ShareData.vectors[0]! n:ℚ)/2^46) (cheb n)) 11) [] = true := by decide +kernel

private theorem pair_shares (Y : Config) (i j : Fin 20) (ij : i<j) :
    ev (normCoord i j (product Y i j)) (total (PairExpansion.share i j) 20) = ∑ k : Fin 20,share Y i j k := by
  let x := normCoord i j (product Y i j)
  rw [ev_total,finRange]
  apply sum_congr rfl
  intro n hn
  let k := Fin.ofNat 20 n
  have hk : k.val=n := Nat.mod_eq_of_lt (mem_range.mp hn)
  by_cases he : k=i ∨ k=j
  · have hz : zeroWord i j n=0 := by rw [←hk]; rcases he with he|he <;> rw [he]; exact (selfWords i j ij).1; exact (selfWords i j ij).2
    have hz' := agree_sound vectorZero x
    change _ = share Y i j k
    unfold PairExpansion.share
    change _ = _
    dsimp only [zeroWord] at hz
    rw [hz]
    rcases he with he|he <;> simp [share,he] <;> exact hz'
  · have e : k≠i ∧ k≠j := not_or.mp he
    change _ = share Y i j k
    simp [share,ij,e.1,e.2,hk]

private theorem zsum (Y : Config) (i j : Fin 20) (ij : i<j) (matchRow : ZonalMatch i j) :
    ev (normCoord i j (product Y i j)) (total (fun k => PairExpansion.zonal i j (Fin.ofNat 12 k)) 12) =
    Z Y i j + Z Y j i := by
  have symm : Z Y j i = Z Y i j := by
    simp only [Z,product,real_inner_comm (Y i) (Y j)]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro c _
    ring
  rw [symm,← two_mul,ev_total]
  unfold Z
  rw [mul_sum,finRange]
  exact sum_congr rfl fun n _ => zonal_expansion_of_row Y i j ij matchRow (Fin.ofNat 12 n)

theorem physical_pair {Y : Config} (hy : admissible Y) (p : Fin 190)
    (kernel : let (i,j) := Order.pair p; agree (data i j).K (rhs i j) = true ∧ ZonalMatch i j)
    (roots : let (i,j) := Order.pair p; DiagonalsOK i j ∧ DiagonalsOK j i)
    (sorted : (Order.pair p).1 < (Order.pair p).2) :
    pricePair Y p = pairShare Y p + onPair (root Y) p + zonalPair Y p := by
  let i := (Order.pair p).1
  let j := (Order.pair p).2
  let x := normCoord i j (product Y i j)
  have ij : i<j := sorted
  have pi : normProduct Y i j=x := by simp [normProduct,x,min_eq_left ij.le,max_eq_right ij.le]
  have ji : product Y j i = product Y i j := real_inner_comm _ _
  have pj : normProduct Y j i=x := by simp [normProduct,x,ji,min_eq_right ij.le,max_eq_left ij.le]
  change agree (data i j).K (rhs i j) = true ∧ ZonalMatch i j at kernel
  change DiagonalsOK i j ∧ DiagonalsOK j i at roots
  have he := agree_sound kernel.1 (normCoord i j (product Y i j))
  rw [rhs,ev_plus,ev_plus,ev_plus,pair_shares Y i j ij,zsum Y i j ij kernel.2,
    root_pair_side hy i j ij i j pi rfl roots.1,root_pair_side hy i j ij j i pj ji roots.2] at he
  change ev x (data i j).K = _
  rw [he]
  unfold pairShare onPair zonalPair
  simp only [Fin.sum_univ_six,Order.repeated,Matrix.cons_val]
  change _ = (∑ k,share Y i j k) + (root Y (i,i,j)+root Y (i,j,i)+root Y (j,i,i)+root Y (j,j,i)+root Y (j,i,j)+root Y (i,j,j)) + (Z Y i j+Z Y j i)
  rw [root_sym Y i j i,root_sym Y j i j]
  ring

#print axioms physical_pair
end
end T20.Octa.Accounting
