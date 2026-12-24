import T20.OctaCanonical
import T20.OctaShapeLabels
import T20.OctaZonalCore
import T20.OctaGramSlice
namespace T20.Octa.Canonical
open Shapes FactorPolynomial Separation.Poly TerminalChebyshev CaseGeometry Finset
open TripleExpansion (X I C frac sq gramDet qkernel)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def E (t : Fin 1140) (Y : Config) (p : Expr) := p.value (sourceCoordinate t Y 0) (sourceCoordinate t Y 1) (sourceCoordinate t Y 2)
def F (t : Fin 1140) (Y : Config) (p : Form) := FactorPolynomial.val p (sourceCoordinate t Y 0) (sourceCoordinate t Y 1) (sourceCoordinate t Y 2)

theorem X_eval (t : Fin 1140) (Y : Config) (a : Nat) : E t Y (X a) = sourceCoordinate t Y a := by
  by_cases h : a=0
  · simp [X,h,E,Expr.v_var]
  by_cases h' : a=1
  · simp [X,h',E,Expr.v_var]
  simp [X,h,h',E,Expr.v_var,sourceCoordinate,Shapes.axis]

theorem I_eval (t : Fin 1140) (Y : Config) (a : ℤ) : F t Y (I a) = a := val_integer ..
theorem C_eval (t : Fin 1140) (Y : Config) (a : ℚ) : F t Y (C a) = (a:ℝ) := val_rat ..
theorem plus_eval (t : Fin 1140) (Y : Config) (a b : Form) : F t Y (TripleExpansion.plus a b) = F t Y a + F t Y b := val_plus ..
theorem sub_eval (t : Fin 1140) (Y : Config) (a b : Form) : F t Y (TripleExpansion.sub a b) = F t Y a - F t Y b := val_sub ..
theorem mul_eval (t : Fin 1140) (Y : Config) (a b : Form) : F t Y (TripleExpansion.mul a b) = F t Y a * F t Y b := val_mul ..
theorem sq_eval (t : Fin 1140) (Y : Config) (a : Form) : F t Y (sq a) = (F t Y a)^2 := by rw [TripleExpansion.sq,mul_eval,pow_two]
theorem frac_eval (t : Fin 1140) (Y : Config) (p : Expr) (d : Nat) (hd : 0<d) :
    F t Y (frac p d) = E t Y p / d := by simp [F,E,frac,TripleExpansion.intFraction,FactorPolynomial.val,Nat.sub_add_cancel hd]
theorem sum_eval (t : Fin 1140) (Y : Config) (f : Nat → Form) (n : Nat) :
    F t Y (FactorPolynomial.sum f n) = ∑ k ∈ range n,F t Y (f k) := val_sum ..
theorem cheb_eval (t : Fin 1140) (Y : Config) (a n : Nat) :
    E t Y (Squares.chebE (X a) n) = mode n (sourceCoordinate t Y a) := by
  rw [← X_eval t Y a]; exact Squares.cheb_value ..

theorem part_at (t : Fin 1140) (a : Fin 3) : (shape t).pairs[a.val]! = makePart t a := by fin_cases a <;> rfl

theorem physical_eval (t : Fin 1140) (Y : Config) (a : Fin 3) (ht : labelOK t) :
    F t Y (physical (shape t) a) = product Y (e t a).1 (e t a).2 := by
  simp only [physical,part_at,makePart,plus_eval,C_eval,mul_eval,frac_eval _ _ _ 1 (by decide),X_eval,coord_sorted]
  let i := (e t a).1
  let j := (e t a).2
  have eq := PairExpansion.physical_eval i j (ht.2.1 a).1 (product Y i j)
  simp only [PairExpansion.physical,Marked.ev,mul_zero,add_zero] at eq
  change _ + _ * _ = _
  simpa [mul_comm] using eq

theorem tail_sum (w : Nat) (x y z : ℝ) (n c e : Nat) :
    tail w x y z n c e = ∑ i ∈ range n,
      (slot w (c >>> (w*i)):ℝ) * (mode ((e >>> (18*i))%64) x *
      mode (((e >>> (18*i))/64)%64) y * mode (((e >>> (18*i))/4096)%64) z) := by
  induction n generalizing c e with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,sum_range_succ',ih]
    simp only [mul_zero,Nat.shiftRight_zero,add_comm _ ((slot w c:ℝ)*_)]
    congr 1
    apply sum_congr rfl
    intro i _
    have h₁ : (c/2^w) >>> (w*i) = c >>> (w*(i+1)) := by
      rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_add]; congr 1; ring
    have h₂ : (e/262144) >>> (18*i) = e >>> (18*(i+1)) := by
      change (e/2^18) >>> (18*i) = _
      rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_add]; congr 1; ring
    rw [h₁,h₂]

theorem remainder_eval (t : Fin 1140) (Y : Config) : F t Y (remainder (shape t)) = residual t Y := by
  change _ = (coeffTable[rowId t]!).eval (sourceCoordinate t Y 0) (sourceCoordinate t Y 1) (sourceCoordinate t Y 2)
  have valid := bank_ok (rowIds t)
  obtain ⟨hd,_⟩ := of_decide_eq_true valid
  simp only [remainder,show (shape t).residual = rowId t from rfl]
  rw [frac_eval _ _ _ _ hd,TerminalChebyshev.Row.eval,tail_sum]
  simp only [E,Expr.v_add,Rank.Zonal.const_value,Squares.total_value,Expr.v_mul,Squares.cheb_value,shape]
  congr 2
  apply sum_congr rfl
  intro i _
  change _ * (mode _ (E t Y (X 0))*mode _ (E t Y (X 1))*mode _ (E t Y (X 2))) = _
  simp only [X_eval]

#print axioms remainder_eval
end
end T20.Octa.Canonical
