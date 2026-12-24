import T20.FaceMask
import T20.FaceEdgeData
import T20.FaceTileFactors
namespace T20.FaceControl
open Finset FaceTile
noncomputable section
abbrev Col := Fin 11
def packed (n : Nat) (f : Nat → Int) := ∑ j ∈ range n,f j * 2^(80*j)
def unit (n : Nat) : Int := (Pair.ones n:ℤ)
theorem unit_eq (n : Nat) : unit n = packed n (fun _ => 1) := by
  have h := congrArg (fun t : Nat => (t:ℤ)) (Pair.oneVector n)
  simpa only [unit,packed,CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h
def tab (x : Nat) (k : Col) (j : Nat) := FacePilot.signed (FaceEdge.raw (Fin.ofNat 120 (x+j/7))) 64 (11*(j%7)+k.val)
def low7 : Int := packed 7 (fun j => ((6-j:Nat):Int))
def high7 : Int := packed 7 (fun j => (j:Int))
def endpoints (n : Nat) (L : Nat → Bool → Int) (v : Bool) := ∑ j ∈ range n, L j v*2^(560*j)
def mix (L : Nat → Bool → Int) (j : Nat) := ((6-j%7:Nat):Int)*L (j/7) false + ((j%7:Nat):Int)*L (j/7) true
def lineWord (n : Nat) (L : Nat → Bool → Int) := low7*endpoints n L false + high7*endpoints n L true

private theorem blocks (n : Nat) (f : Nat → Int) :
    (∑ j ∈ range (7*n),f j) = ∑ x ∈ range n,∑ k ∈ range 7,f (7*x+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (fun x => ∑ k ∈ range 7,f (7*x+k)) n]
theorem mix_eq (n : Nat) (L : Nat → Bool → Int) : packed (7*n) (mix L) = lineWord n L := by
  rw [packed,blocks,lineWord,endpoints,endpoints,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [low7,high7,packed,packed,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl; intro k hk
  have lt : k<7 := mem_range.mp hk
  have dv : (7*x+k)/7=x := by omega
  have md : (7*x+k)%7=k := by omega
  change (((6-(7*x+k)%7:Nat):Int)*L ((7*x+k)/7) false + (((7*x+k)%7:Nat):Int)*L ((7*x+k)/7) true)*2^(80*(7*x+k)) = _
  rw [dv,md,show 80*(7*x+k)=560*x+80*k by omega,pow_add]; ring

def mask (n : Nat) (z : Int) := FaceMask.passed z (Pair.ones n)
private theorem selectAll (n j : Nat) (hj : j<n) : FaceMask.selected (Pair.ones n) j = true := by
  have q := CAP.slot_packSum 80 n (fun _ => 1) (fun _ _ => by decide) j hj
  rw [← Pair.oneVector] at q
  have z := congrArg (fun v : Nat => v.testBit 0) q
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow] at z
  simpa only [FaceMask.selected,show decide (0<80)=true from rfl,Bool.true_and,Nat.zero_add,Nat.testBit_one_zero] using z

theorem lower {n : Nat} {v : Nat → ℤ} {z : Int} (rep : z = packed n (fun i => v i+2^70))
    (bounds : ∀ i<n, |v i| ≤ 2^69) (ok : mask n z = true) (j : Nat) (hj : j<n) : 0≤v j := by
  let f (i : Nat) := (v i+2^70).toNat
  have pos (i : Nat) (hi : i<n) : 0 ≤ v i+2^70 := by have := (abs_le.mp (bounds i hi)).1; omega
  have lt (i : Nat) (hi : i<n) : f i < 2^80 := by have := (abs_le.mp (bounds i hi)).2; dsimp [f]; omega
  have eq : CAP.packSum 80 n f = z.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1),rep]
    simp only [packed,CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact sum_congr rfl fun i hi => congrArg (·*(2:ℤ)^(80*i)) (Int.toNat_of_nonneg (pos i (mem_range.mp hi)))
  have h := FaceMask.bit z _ _ ok (selectAll n j hj)
  rw [←eq,CAP.slot_packSum 80 n f lt j hj] at h
  dsimp [f] at h; omega
structure Bank where
  bins : Nat
  first : Nat
  col : Col → Nat
def nRows (b : Bank) := 7*b.bins
def Bound (b : Bank) := ∀ k, b.col k<2^(80*nRows b) ∧
    ∀ j : Fin (nRows b),(CAP.slot 80 (b.col k) j.val:ℤ)-2^31 = tab b.first k j ∧ |tab b.first k j| ≤ 2^28
def signedCol (b : Bank) (k : Col) := (b.col k:ℤ)-2^31*unit (nRows b)
def loss (z : Col → Int) := 6*(2:Int)^26-∑ k,min 0 (z k)
def actual (b : Bank) (z : Col → Int) (L : Nat → Bool → Int) (j : Nat) :=
  6*((∑ k,z k*tab b.first k j)-loss z)-262144*mix L j
def fullWord (b : Bank) (z : Col → Int) (L : Nat → Bool → Int) :=
  (2:ℤ)^70 * unit (nRows b) + 6*((∑ k,z k*signedCol b k)-loss z * unit (nRows b)) - 262144*lineWord b.bins L

private theorem col_eq (b : Bank) (hb : Bound b) (k : Col) : signedCol b k = packed (nRows b) (tab b.first k) := by
  have sum : (b.col k:ℤ) = packed (nRows b) (fun j => (CAP.slot 80 (b.col k) j:ℤ)) := by
    simpa only [packed,CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun v : Nat => (v:Int)) (CAP.packSum_slot 80 (nRows b) (b.col k) (hb k).1).symm
  rw [signedCol,sum,unit_eq]
  unfold packed
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have e := ((hb k).2 ⟨j,mem_range.mp hj⟩).1
  change (CAP.slot 80 (b.col k) j:ℤ)-2^31 = tab b.first k j at e
  rw [←e]; ring

private theorem addP (n : Nat) (a b : Nat → ℤ) : packed n a+packed n b = packed n (fun j => a j+b j) := by simp [packed,add_mul,sum_add_distrib]
private theorem subP (n : Nat) (a b : Nat → ℤ) : packed n a-packed n b = packed n (fun j => a j-b j) := by simp [packed,sub_mul,sum_sub_distrib]
private theorem scaleP (n : Nat) (x : ℤ) (f : Nat → ℤ) : x*packed n f=packed n (fun j => x*f j) := by
  unfold packed; rw [mul_sum]; exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
private theorem sumP (n : Nat) (f : Col → Nat → ℤ) : (∑ k,packed n (f k))=packed n (fun j => ∑ k,f k j) := by
  unfold packed; simp_rw [sum_mul]; exact sum_comm

theorem full_eq (b : Bank) (hb : Bound b) (z : Col → Int) (L : Nat → Bool → Int) :
    fullWord b z L=packed (nRows b) (fun j => actual b z L j+2^70) := by
  simp only [fullWord,col_eq b hb,unit_eq,← mix_eq,nRows,scaleP,sumP,subP,addP]
  change packed (nRows b) _=packed (nRows b) _
  apply congrArg (packed (nRows b))
  funext j; unfold actual; ring

def small (b : Bank) (z : Col → Int) (L : Nat → Bool → Int) :=
  decide ((∑ k,|z k|) ≤ 12*(2:ℤ)^28 ∧ ∀ q : Fin b.bins, ∀ v,|L q.val v| ≤ 2^45)
def check (b : Bank) (z : Col → Int) (L : Nat → Bool → Int) := small b z L && mask (nRows b) (fullWord b z L)

private theorem absDiff (x y : ℤ) : |x-y| ≤ |x|+|y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
theorem actual_bound (b : Bank) (hb : Bound b) (z : Col → Int) (L : Nat → Bool → Int) (hs : small b z L=true)
    (j : Nat) (hj : j<nRows b) : |actual b z L j| ≤ 2^69 := by
  obtain ⟨mag,hL⟩ := of_decide_eq_true hs
  have q : j/7<b.bins := by unfold nRows at hj; omega
  have dot : |∑ k,z k*tab b.first k j| ≤ 12*2^56 := calc
    _ ≤ ∑ k,|z k*tab b.first k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k,|z k| * (2:ℤ)^28 := sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hb k).2 ⟨j,hj⟩).2 (abs_nonneg _)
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
  norm_num; linarith only [dot,fee,lm,absDiff (∑ k,z k*tab b.first k j) (loss z)]

theorem controls (b : Bank) (hb : Bound b) (z : Col → Int) (L : Nat → Bool → Int)
    (ok : check b z L = true) (q : Fin b.bins) (k : Fin 7) :
    (((6-k.val:Nat):ℤ)*L q false+(k.val:ℤ)*L q true)*262144 ≤
      6*((∑ l,z l*FacePilot.signed (FaceEdge.raw (Fin.ofNat 120 (b.first+q.val))) 64 (11*k.val+l.val))-loss z) := by
  have h := Bool.and_eq_true_iff.mp ok
  let j := 7*q.val+k.val
  have hj : j < nRows b := by dsimp [j,nRows]; omega
  have v := lower (full_eq b hb z L) (actual_bound b hb z L h.1) h.2 j hj
  have div : j/7=q.val := by dsimp [j]; omega
  have md : j%7=k.val := by dsimp [j]; omega
  unfold actual mix tab at v
  simp only [div,md] at v
  linarith only [v]
#print axioms controls
end
end T20.FaceControl
