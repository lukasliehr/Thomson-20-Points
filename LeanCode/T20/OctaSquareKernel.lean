import T20.OctaBalance
import T20.FactorPolynomial
import T20.OctaSquares
namespace T20.Octa.Squares
open Separation.Poly CAP.Bernstein WsosData TerminalChebyshev Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def chebE (x : Expr) : Nat → Expr
  | 0 => .lit 1
  | 1 => x
  | n+2 => .lit 2*x*chebE x (n+1)-chebE x n

def totalE (f : Nat → Expr) : Nat → Expr
  | 0 => .lit 0
  | n+1 => totalE f n + f n

def basisE (v : Nat) : Expr :=
  chebE (.var 0) (v%8) * chebE (.var 1) (v/8%8) * chebE (.var 2) (v/64)

def columnE (B : Block) (c : Nat) : Expr :=
  let E := basis B.d
  totalE (fun h => Rank.Zonal.const (sdig 32 B.coefficients (B.cols*h+c)) * basisE E[h]!) E.size

def squareE (B : Block) : Expr :=
  totalE (fun c => let g := columnE B c; g*g) B.cols

def params (d : Nat) : Params := ⟨2*d,128,112,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩
def checkBlock (r b : Nat) := let B := (banks[r]!)[b]!
  check (params B.d) (WsosPolys.rows[r]!)[b]! 1 (squareE B)

theorem total_value (f : Nat → Expr) (n : Nat) (x y z : ℝ) :
    (totalE f n).value x y z = ∑ h ∈ range n,(f h).value x y z := by
  induction n with
  | zero => simp [totalE,Expr.v_lit]
  | succ n ih => rw [totalE,Expr.v_add,sum_range_succ,ih]

theorem cheb_value (p : Expr) (n : Nat) (x y z : ℝ) :
    (chebE p n).value x y z = mode n (p.value x y z) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebE,Expr.v_lit,mode]
  | one => simp [chebE,mode]
  | more n h₀ h₁ =>
    simp only [chebE,Rank.Zonal.sub_value,Expr.v_mul,Expr.v_lit,h₀,h₁,Nat.cast_ofNat,mode]
    rw [show ((n+2:Nat):ℤ) = (n:ℤ)+2 by push_cast;ring,Polynomial.Chebyshev.T_add_two]
    simp [Polynomial.eval_mul]

theorem basis_value (v : Nat) (x y z : ℝ) :
    (basisE v).value x y z = mode (v%8) x * mode (v/8%8) y * mode (v/64) z := by
  simp [basisE,Expr.v_mul,cheb_value,Expr.v_var]

theorem column_value (B : Block) (t : Fin 1140) (c : Nat) (Y : Config) :
    (columnE B c).value (cellCoord t 0 Y) (cellCoord t 1 Y) (cellCoord t 2 Y) / 2^28 = column B t c Y := by
  unfold columnE column
  rw [total_value,sum_div]
  exact sum_congr rfl fun h _ => by simp [Expr.v_mul,Rank.Zonal.const_value,basis_value];ring

theorem check_sound_real {r b : Nat} (h : checkBlock r b = true) (t : Fin 1140) (Y : Config) :
    let B := (banks[r]!)[b]!
    pEval (params B.d) (WsosPolys.rows[r]!)[b]! (cellCoord t 0 Y) (cellCoord t 1 Y) (cellCoord t 2 Y) / 2^56 =
      ∑ c ∈ range B.cols,(column B t c Y)^2 := by
  have eq := check_sound h (cellCoord t 0 Y) (cellCoord t 1 Y) (cellCoord t 2 Y)
  simp only [Nat.cast_one,one_mul,squareE,total_value,Expr.v_mul] at eq
  dsimp only
  rw [← eq,sum_div]
  exact sum_congr rfl fun c _ => by rw [← column_value];ring

end
end T20.Octa.Squares
