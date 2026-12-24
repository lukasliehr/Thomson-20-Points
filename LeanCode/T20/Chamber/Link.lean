import T20.Chamber.Atoms
import T20.Chamber.Exclusion

namespace T20.Chamber.Price
open CaseGeometry Finset
noncomputable section

structure Assigned where
  term : Triple
  i : PairId
  j : PairId
  k : PairId

structure Certificate where
  single : PairId → Single
  line : Fin 1140 → Assigned
  trace : ℤ

def label (i j : Label) : PairId := Fin.ofNat 190 (TerminalDomain.pairIndex i j)

theorem consistent : ∀ i j : Label, i < j → endpoints (label i j)=(i,j) := by decide +kernel

def bill (r : Row) : ℤ :=
  if r=0 then 150881602558688757091000000 else 150881675011624216669000000

theorem bill_eq (r : Row) : (bill r:ℝ)/10^24=Bound r := by
  fin_cases r <;> norm_num [Bound,bill]

namespace Certificate
def rangeOK (W : Certificate) (r : Row) := ∀ p : PairId,
  (W.single p).data.lo ≤ (gbox r p).1 ∧ (gbox r p).2 ≤ (W.single p).data.hi

def total (W : Certificate) : ℤ := ∑ t : Fin 1140, (W.line t).term.lower
def loss (W : Certificate) : ℤ :=
  ∑ i : Label, ∑ j : Label, if i<j then (W.single (label i j)).error else 0

def argument (W : Certificate) (Y : Config) (p : PairId) :=
  (W.single p).arg (raw Y p)

def amount (W : Certificate) (Y : Config) :=
  ∑ i : Label, ∑ j : Label, if i<j then
    Marked.ev (W.argument Y (label i j)) (W.single (label i j)).data.K else (0:ℝ)

def piece (W : Certificate) (Y : Config) (t : Fin 1140) :=
  let a := W.line t
  a.term.data.eval (W.argument Y a.i) (W.argument Y a.j) (W.argument Y a.k)

def sumPieces (W : Certificate) (Y : Config) := ∑ t : Fin 1140, W.piece Y t

theorem inside {W : Certificate} {r : Row} (ok : W.rangeOK r)
    {Y : Config} (box : RestrictedBox r Y) (p : PairId) : (W.single p).inside (raw Y p) :=
  ⟨(Rat.cast_le.mpr (ok p).1).trans (box p).1,
    (box p).2.trans (Rat.cast_le.mpr (ok p).2)⟩

theorem from_triples {W : Certificate} {r : Row} (ok : W.rangeOK r)
    {Y : Config} (box : RestrictedBox r Y) : (W.total:ℝ)/10^24 ≤ W.sumPieces Y := by
  have axis (p : PairId) := Single.normalized (inside ok box p)
  simp only [total,sumPieces,Int.cast_sum,sum_div]
  exact sum_le_sum fun t _ => (W.line t).term.bound (axis _) (axis _) (axis _)

theorem from_pairs {W : Certificate} {r : Row} (ok : W.rangeOK r)
    {Y : Config} (hy : admissible Y) (box : RestrictedBox r Y) :
    W.amount Y - (W.loss:ℝ)/10^24 ≤ energy Y := by
  simp only [amount,loss,energy,Int.cast_sum,sum_div,←sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with h
  · have v := Single.price (inside ok box (label i j))
    have eq : 2-2*raw Y (label i j) = ‖Y i-Y j‖^2 := by
      rw [raw,consistent i j h,norm_sub_sq_real,hy.2,hy.2]
      simp only [product]
      ring
    rw [eq,Real.sqrt_sq (norm_nonneg _)] at v
    exact v
  · simp

def Balance (W : Certificate) (r : Row) := ∀ Y : Config, Eligible r Y → RestrictedBox r Y →
  W.sumPieces Y - (W.trace:ℝ)/10^24 ≤ W.amount Y

theorem last {W : Certificate} {r : Row} (ok : W.rangeOK r)
    (paid : bill r ≤ W.total-W.trace-W.loss) (balance : W.Balance r) : LastComparison r := by
  intro Y hy box
  have h : (bill r:ℝ) ≤ (W.total:ℝ)-W.trace-W.loss := by exact_mod_cast paid
  rw [←bill_eq]
  linarith only [h,from_triples ok box,from_pairs ok hy.1 box,balance Y hy box]

#print axioms last
end Certificate
end
end T20.Chamber.Price
