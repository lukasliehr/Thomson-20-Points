import T20.OctaOffset
import T20.OctaPairPolys
import T20.OctaShares
namespace T20.Octa.PairExpansion
open Marked TerminalDomain TerminalMinorant TerminalChebyshev Finset
noncomputable section

def total (f : Nat → Coeffs) : Nat → Coeffs
  | 0 => []
  | n+1 => plus (total f n) (f n)

theorem ev_total (x : ℝ) (n : Nat) (f : Nat → Coeffs) :
    ev x (total f n) = ∑ j ∈ range n, ev x (f j) := by
  induction n with
  | zero => simp [total,ev]
  | succ n ih => simp only [total,ev_plus,ih,sum_range_succ]

def fromInt (p : List ℤ) (d : Nat) : Coeffs := p.map (fun a => (a:ℚ)/d)
def powP (p : Coeffs) : Nat → Coeffs
  | 0 => [1]
  | n+1 => times (powP p n) p
theorem ev_powP (p : Coeffs) (n : ℕ) (x : ℝ) : ev x (powP p n) = (ev x p)^n := by
  induction n with
  | zero => simp [powP,ev]
  | succ n ih => rw [powP,ev_times,ih,pow_succ]

def cheb : Nat → Coeffs
  | 0 => [1]
  | 1 => [0,1]
  | n+2 => plus (0::scale 2 (cheb (n+1))) (scale (-1) (cheb n))

theorem ev_cheb (x : ℝ) (n : Nat) : ev x (cheb n) = mode n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb,ev,mode]
  | one => simp [cheb,ev,mode]
  | more n h₀ h₁ =>
    simp only [cheb,ev_plus,ev,ev_scale,h₀,h₁,Rat.cast_zero,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,mode]
    rw [show ((n+2:Nat):ℤ) = (n:ℤ)+2 by push_cast;ring,Polynomial.Chebyshev.T_add_two]
    simp [Polynomial.eval_mul]; ring

def share (i j : Fin 20) (k : Nat) : Coeffs :=
  let id := ShareData.ids[20*pairIndex i j+k]!
  let row := ShareData.vectors[id]!
  total (fun n => scale ((sdig 64 row n:ℚ)/2^46) (cheb n)) 11

def linear (i j : Fin 20) : Coeffs := fromInt PairData.rootBank[PairData.linearIds[20*i.val+j.val]!]! (2^56)
def diag (i j : Fin 20) (k : Nat) : Coeffs := fromInt PairData.rootBank[PairData.diagIds[6*(20*i.val+j.val)+k]!]! (2^56)
def physical (i j : Fin 20) : Coeffs := let r := data i j; [(r.lo+r.hi)/2,(r.hi-r.lo)/2]
def radial (i j : Fin 20) : Coeffs := plus [1] (scale (-1) (times (physical i j) (physical i j)))
def diagonals (i j a b : Fin 20) : Coeffs :=
  plus (plus [2*biasQ a] (linear a b)) (total (fun k => times (powP (radial i j) k) (diag a b k)) 6)

def zonal (i j : Fin 20) (k : Fin 12) : Coeffs :=
  let v := PairData.zonalPair[12*pairIndex i j+k.val]!
  scale (2*(v:ℚ)/2^92) (compose (fromInt (zFormula k).num (zFormula k).denominator) (physical i j))

def rhs (i j : Fin 20) : Coeffs := plus (total (fun a => share i j a) 20)
  (plus (plus (diagonals i j i j) (diagonals i j j i)) (total (fun k => zonal i j (Fin.ofNat 12 k)) 12))

def agree (a b : Coeffs) := (plus a (scale (-1) b)).all fun q => decide (q=0)

theorem agree_sound {a b : Coeffs} (h : agree a b=true) (x : ℝ) : ev x a = ev x b := by
  have ze (p : Coeffs) (hz : p.all (fun q => decide (q=0))=true) : ev x p=0 := by
    induction p with
    | nil => rfl
    | cons z zs ih => simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hz; simp [ev,hz.1,ih hz.2]
  have hp := ze _ h
  rw [ev_plus,ev_scale] at hp
  norm_num at hp
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem first_pair : agree (data 0 1).K (rhs 0 1) = true := by decide +kernel

theorem first_pair_account (x : ℝ) : ev x (data 0 1).K = ev x (rhs 0 1) := agree_sound first_pair x

#print axioms first_pair_account
end
end T20.Octa.PairExpansion
