import T20.Rank.BulkLinesTables

namespace T20.Rank.Bulk.Block
open FaceControl Finset FaceBanks
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 65000

def actual (d : Part) (z : Col → ℤ) (L : ℕ → Bool → ℤ) (j : ℕ) :=
  6*((∑ k,z k * sample d k j)-loss z)-262144*mix L j

def full (d : Part) (z : Col → ℤ) (L : ℕ → Bool → ℤ) :=
  (2:ℤ)^70 * flags d + 6*((∑ k,z k*constants d k)-loss z*flags d) - 262144*FaceControl.lineWord (bins d) L

private theorem addP (n : Nat) (a b : Nat → ℤ) : packed n a+packed n b = packed n (fun j => a j+b j) := by simp [packed,add_mul,sum_add_distrib]
private theorem subP (n : Nat) (a b : Nat → ℤ) : packed n a-packed n b = packed n (fun j => a j-b j) := by simp [packed,sub_mul,sum_sub_distrib]
private theorem scaleP (n : Nat) (x : ℤ) (f : Nat → ℤ) : x*packed n f=packed n (fun j => x*f j) := by
  unfold packed; rw [mul_sum]; exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
private theorem sumP (n : Nat) (f : Col → Nat → ℤ) : (∑ k,packed n (f k))=packed n (fun j => ∑ k,f k j) := by
  unfold packed; simp_rw [sum_mul]; exact sum_comm


theorem packed_full (d : Part) (z : Col → ℤ) (L : ℕ → Bool → ℤ) :
    full d z L = packed (rows d) (fun j => actual d z L j+2^70) := by
  simp only [full,exactValues,exactFlags,unit_eq,← mix_eq,rows,scaleP,sumP,subP,addP]
  change packed (rows d) _=packed (rows d) _
  apply congrArg (packed (rows d))
  funext j
  unfold actual
  ring

private theorem absDiff (x y : ℤ) : |x-y| ≤ |x|+|y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

theorem actual_bound (d : Part) (z : Col → ℤ) (L : ℕ → Bool → ℤ)
    (mag : (∑ k, |z k|) ≤ 12*2^28) (hL : ∀ j : Fin (bins d), ∀ b, |L j.val b| ≤ 2^45)
    (j : ℕ) (hj : j < rows d) : |actual d z L j| ≤ 2^69 := by
  have q : j/7<bins d := by unfold rows at hj; omega
  have dot : |∑ k,z k*sample d k j| ≤ 12*2^56 := calc
    _ ≤ ∑ k,|z k*sample d k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k,|z k| * (2:ℤ)^28 := sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bounded d k ⟨j,hj⟩) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; linarith only [mag]
  have fee : |loss z| ≤ 6*2^26+12*2^28 := by
    have mn : |∑ k,min 0 (z k)| ≤ ∑ k,|z k| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
      by_cases m : z k<0
      · rw [min_eq_right m.le]
      · simp only [min_eq_left (le_of_not_gt m),abs_zero]; exact abs_nonneg _)
    exact (absDiff _ _).trans (by norm_num; linarith)
  have lm : |mix L j| ≤ 12*2^45 := by
    have lhs := hL ⟨j/7,q⟩ false
    have rhs := hL ⟨j/7,q⟩ true
    have a : ((6-j%7:Nat):ℤ) ≤ 6 := by omega
    have d : ((j%7:Nat):ℤ) ≤ 6 := by omega
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
    exact (add_le_add (mul_le_mul a lhs (abs_nonneg _) (by decide)) (mul_le_mul d rhs (abs_nonneg _) (by decide))).trans (by norm_num)
  unfold actual
  refine (absDiff _ _).trans ?_
  rw [abs_mul,abs_mul]
  norm_num; linarith only [dot,fee,lm,absDiff (∑ k,z k*sample d k j) (loss z)]


def test (d : Part) (z : Col → ℤ) (r : ℕ) :=
  decide (FaceEnum.sumF (fun k => |z k|) ≤12*(2:ℤ)^28) && Scatter.smallRow r &&
    Pair.forceInt ((2^70*flags d)+6*(FaceEnum.sumF (fun k => FaceGuarded.product (z k) (constants d k))-
      (6*2^26-FaceEnum.sumF (fun k => min 0 (z k)))*flags d)-262144*
      (FaceRoot.Control.low*Scatter.pack r false+FaceRoot.Control.high*Scatter.pack r true))
      (fun v => FaceMask.passed v (flags d).toNat)

theorem controls {d : Part} {w : ℕ} {z : Col → ℤ} (ok : test d z (row w d) = true)
    {i : ℕ} (hi : i < bins d) :
    Tile.checkLine (knotAt d i) z (Sliced.field (row w d) i) = true := by
  let r := row w d
  let L := Sliced.field r
  have sz : r < 2^(128*bins d) := Scatter.row_limit _ _ _
  have cap := length d
  have h : test d z r = true := ok
  simp only [test,Bool.and_eq_true_iff,FaceGuarded.product_eq,Pair.forceInt_eq,
    FaceEnum.sumF_spec,decide_eq_true_eq,FaceRoot.Control.layout.2.2.1,
    FaceRoot.Control.layout.2.2.2.1,Scatter.packed r _ cap sz] at h
  have entries (q : Fin (bins d)) (b : Bool) : |L q.val b| ≤ 2^45 := by
    have inc : b.toNat ≤ 1 := by cases b <;> decide
    let j : Fin 128 := ⟨2*q.val+b.toNat,by omega⟩
    have e := Scatter.valid_slot r j h.1.2
    change |FaceQueue.signed64 (Scatter.field64 r b q.val)| ≤ 2^45 at e
    rw [Scatter.field_eq] at e
    exact e
  have proof : FaceControl.mask (rows d) (full d z L) = true := by
    have eq : (flags d).toNat = Pair.ones (rows d) := by rw [exactFlags]; rfl
    rw [eq] at h
    exact h.2
  apply decide_eq_true
  intro k
  let j := 7*i+k.val
  have hj : j < rows d := by dsimp [j,rows];omega
  have v := lower (packed_full d z L) (actual_bound d z L h.1.1 entries) proof j hj
  have div : j/7=i := by dsimp [j];omega
  have md : j%7=k.val := by dsimp [j];omega
  have m : Fin.ofNat 7 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have c : ((6-k.val:Nat):ℤ) = 6-(k.val:ℤ) := by omega
  simp only [actual,mix,sample,div,md,m,c,loss] at v
  change ((6-(k.val:ℤ))*L i false+k.val*L i true)*262144 ≤ 6*Tile.lineNumerator (knotAt d i) k z
  unfold Tile.lineNumerator
  linarith only [v]
#print axioms controls
end
end T20.Rank.Bulk.Block
