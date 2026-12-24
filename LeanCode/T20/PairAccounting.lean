import T20.PairStaged
import T20.GraphBudget
import Mathlib.Tactic
namespace T20.Pair.Accounting
open Finset T20.Pair T20.Routing
set_option maxHeartbeats 1000000

def code (s mask u k : Nat) := (u >>> (s*k)) &&& mask

theorem words_eq (s mask n u : Nat) : wordSum s mask n u = ∑ k ∈ range n, code s mask u k := by
  induction n generalizing u with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [wordSum,ih,sum_range_succ']
    simp only [code,← Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm s (s*_),Nat.mul_zero,Nat.shiftRight_zero]
    exact add_comm _ _
def magWord (v centre : Nat) := (v-centre)+(centre-v)
theorem squares_eq (s mask centre n u : Nat) : squareSum s mask centre n u =
    ∑ k ∈ range n, (magWord (code s mask u k) centre)^2 := by
  induction n generalizing u with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [squareSum,ih,sum_range_succ']
    simp only [code,← Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm s (s*_),magWord,Nat.mul_zero,Nat.shiftRight_zero,pow_two]
    exact add_comm _ _

def fee (x : GraphInput) (k : Nat) : ℤ := (bytes x.fees (8*k) 8 : ℤ)-2^63
def scalarTrace (x : GraphInput) : ℤ := (squareSum (x.width+1) (2^(x.width+1)-1) (2^x.width) 500 x.payload : ℤ)*2^(2*(15-x.width))
def ledgerTotal (x : GraphInput) : ℤ := (∑ k ∈ range 190, fee x k)-2^26*scalarTrace x

theorem sameFeeWord (x : GraphInput) (k : Nat) : bytes x.fees (8*k) 8 = code 64 (2^64-1) x.fees k := by
  simp only [bytes,code,Nat.one_shiftLeft]; congr 2; omega
theorem fees_eq (x : GraphInput) : (wordSum 64 (2^64-1) 190 x.fees : ℤ)-190*2^63 = ∑ k ∈ range 190, fee x k := by
  rw [words_eq]; simp only [fee,sameFeeWord,sum_sub_distrib,Nat.cast_sum]; simp
private theorem mag_cast (v b : Nat) : ((magWord v b : Nat):ℤ)^2 = ((v:ℤ)-b)^2 := by
  by_cases h : b ≤ v
  · simp [magWord,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
  · have he := Nat.le_of_not_ge h
    simp [magWord,Nat.sub_eq_zero_of_le he,Nat.cast_sub he]; ring
theorem squares_field (x : GraphInput) : ((squareSum (x.width+1) (2^(x.width+1)-1) (2^x.width) 500 x.payload : Nat):ℤ) =
    ∑ j ∈ range 500, (rawField x.payload x.width j)^2 := by
  rw [squares_eq]; push_cast
  refine sum_congr rfl fun j _ => ?_
  have h := mag_cast (code (x.width+1) (2^(x.width+1)-1) x.payload j) (2^x.width)
  simpa only [rawField,code,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat] using h

theorem total_strict (x : GraphInput) (ok : totalOK x = true) : 150881568334*(2:ℤ)^56 < ledgerTotal x * 10^9 := by
  let T := (wordSum 64 (2^64-1) 190 x.fees:ℤ)-190*2^63-(2^26:ℤ)*(squareSum (x.width+1) (2^(x.width+1)-1) (2^x.width) 500 x.payload:ℤ)*2^(2*(15-x.width))
  have raw : ((0<T) && (T<2^76) && (T/2^14)*10^9 > 150881568334*2^42) = true := ok
  have threshold : (T/2^14)*10^9 > 150881568334*2^42 := by simpa [Bool.and_eq_true_iff,and_assoc] using (Bool.and_eq_true_iff.mp raw).2
  have teq : ledgerTotal x = T := by unfold ledgerTotal scalarTrace T; rw [← fees_eq]; ring
  rw [teq]; norm_num at threshold ⊢; omega

def rowRank : Fin 6 → Nat := ![9,3,4,3,2,4]
def rowOff : Fin 6 → Nat := ![0,9,12,16,19,21]
def actualGram (x : GraphInput) (l : Fin 6) (i j : Nat) : Int :=
  pairGram x.payload x.width i j (rowRank l) (rowOff l)
noncomputable def factorAt (x : GraphInput) (q : Nat) : ℝ :=
  (rawField x.payload x.width q:ℝ)*(2:ℝ)^(15-x.width)/(2:ℝ)^15
noncomputable def factor (x : GraphInput) (l : Fin 6) (a : Fin (rowRank l)) (i : Fin 20) : ℝ :=
  factorAt x (20*(rowOff l+a.val)+i.val)
private theorem dot_eq (u w i j n o : Nat) : dotRows u w i j n o =
    ∑ a ∈ range n, rawField u w (20*(o+a)+i)*rawField u w (20*(o+a)+j) := by
  induction n generalizing o with
  | zero => simp [dotRows]
  | succ n ih =>
    rw [dotRows,ih,sum_range_succ']; simp only [Nat.add_zero]
    have sh (a : Nat) : o+1+a = o+(a+1) := by omega
    simp_rw [sh]; exact add_comm ..
theorem gram_real (x : GraphInput) (l : Fin 6) (i j : Fin 20) :
    T20.Harmonic.gram (factor x l) i j = (actualGram x l i j:ℝ)/2^30 := by
  unfold T20.Harmonic.gram factor actualGram pairGram
  rw [Fin.sum_univ_eq_sum_range (fun a => factorAt x (20*(rowOff l+a)+i.val)*factorAt x (20*(rowOff l+a)+j.val)) (rowRank l), dot_eq]
  push_cast
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun a _ => ?_
  unfold factorAt
  rw [two_mul (15-x.width),pow_add]; ring
private theorem offset_bound : ∀ l : Fin 6, ∀ a : Fin (rowRank l), rowOff l+a.val < 25 := by decide +kernel
private def rowIndex (p : (l : Fin 6) × Fin (rowRank l)) : Fin 25 :=
  ⟨rowOff p.1+p.2.val, offset_bound _ _⟩
private theorem rowIndex_bij : Function.Bijective rowIndex := by
  constructor
  · exact (by decide +kernel : ∀ a b, rowIndex a = rowIndex b → a=b)
  · exact (by decide +kernel : ∀ b, ∃ a, rowIndex a=b)
private theorem rowBlocks (f : Nat → ℝ) :
    (∑ l : Fin 6, ∑ a : Fin (rowRank l), f (rowOff l+a.val)) = ∑ r : Fin 25, f r.val := by
  exact (Fintype.sum_sigma (fun p => f (rowIndex p).val)).symm.trans ((Equiv.ofBijective rowIndex rowIndex_bij).sum_comp (fun r => f r.val))
private theorem rectangle (f : Nat → ℝ) (w m : Nat) :
    ∑ r ∈ range m, ∑ i ∈ range w, f (w*r+i) = ∑ k ∈ range (w*m), f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
theorem rows_layout (f : Nat → ℝ) :
    ∑ i : Fin 20, ∑ l : Fin 6, ∑ a : Fin (rowRank l), f (20*(rowOff l+a.val)+i.val) = ∑ k ∈ range 500, f k := by
  rw [sum_comm]
  calc
    _ = ∑ l : Fin 6, ∑ a : Fin (rowRank l), ∑ i : Fin 20, f (20*(rowOff l+a.val)+i.val) :=
      sum_congr rfl fun l _ => sum_comm
    _ = ∑ r : Fin 25, ∑ i : Fin 20, f (20*r.val+i.val) := rowBlocks (fun r => ∑ i : Fin 20, f (20*r+i.val))
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun r => ∑ i : Fin 20, f (20*r+i.val)) 25]
      exact (sum_congr rfl (fun r _ => Fin.sum_univ_eq_sum_range (fun i => f (20*r+i)) 20)).trans (rectangle f 20 25)
theorem trace_real (x : GraphInput) :
    (∑ i : Fin 20, ∑ l : Fin 6, T20.Harmonic.gram (factor x l) i i) = (scalarTrace x:ℝ)/2^30 := by
  calc
    _ = ∑ k ∈ range 500, (factorAt x k)^2 := by
      exact (rows_layout (fun k => factorAt x k * factorAt x k)).trans (sum_congr rfl fun k _ => (pow_two _).symm)
    _ = _ := by
      unfold scalarTrace; rw [squares_field]; push_cast
      rw [sum_mul,sum_div]; refine sum_congr rfl fun j _ => ?_
      unfold factorAt; rw [two_mul (15-x.width),pow_add]; ring
private def keep (i : Nat) : List Nat → List Nat
  | [] => []
  | j::js => if i < j then rankOf i j :: keep i js else keep i js
private def visits (js : List Nat) : List Nat → List Nat
  | [] => []
  | i::is => keep i js ++ visits js is
private theorem indices_exact : visits (List.range 20) (List.range 20) = List.range 190 := by decide +kernel
theorem rank_bound : ∀ i j : Fin 20, i < j → rankOf i.val j.val < 190 := by decide +kernel
private theorem keep_sum (i : Nat) (js : List Nat) (f : Nat → ℝ) :
    ((keep i js).map f).sum = (js.map (fun j => if i < j then f (rankOf i j) else 0)).sum := by
  induction js with
  | nil => simp [keep]
  | cons j js ih => by_cases h : i < j <;> simp [keep,h,ih]
private theorem visit_sum (js is_ : List Nat) (f : Nat → ℝ) :
    ((visits js is_).map f).sum = (is_.map (fun i => (js.map (fun j => if i < j then f (rankOf i j) else 0)).sum)).sum := by
  induction is_ with
  | nil => simp [visits]
  | cons i is_ ih => simp only [visits,List.map_append,List.sum_append,List.map_cons,List.sum_cons,keep_sum,ih]
private theorem listRange (f : Nat → ℝ) (n : Nat) : ∑ i ∈ range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [sum_range_succ,List.range_succ,ih]

theorem pairs_rank (f : Nat → ℝ) : T20.Harmonic.pairs (fun i j => f (rankOf i.val j.val)) = ∑ k ∈ range 190, f k := by
  let a := fun i j : Nat => if i < j then f (rankOf i j) else 0
  change (∑ i : Fin 20, ∑ j : Fin 20, a i.val j.val) = _
  calc
    _ = ∑ i : Fin 20, ∑ j ∈ range 20, a i.val j := sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (a i.val) 20
    _ = ∑ i ∈ range 20, ∑ j ∈ range 20, a i j := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range 20, a i j) 20
    _ = ∑ i ∈ range 20, ((List.range 20).map (a i)).sum := sum_congr rfl fun i _ => listRange (a i) 20
    _ = _ := by rw [listRange, listRange f 190, ← indices_exact,visit_sum]
end T20.Pair.Accounting
