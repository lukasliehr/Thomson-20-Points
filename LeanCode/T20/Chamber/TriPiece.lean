import T20.Chamber.TriBundle
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

def which (t : T) (p : PairId) : A :=
  if p=key t 0 then 0 else if p=key t 1 then 1 else 2

def has (t : T) (p : PairId) : Bool := key t (which t p) == p

def aligned (t : T) (a : Assigned) := has t a.i && has t a.j && has t a.k

def series (width : Nat) (a b c : A) : Nat → Nat → Nat → Expr
  | 0,_,_ => .lit 0
  | n+1,x,e =>
    Rank.Zonal.const (TerminalChebyshev.slot width x) *
      (Octa.Squares.chebE (.var a) (e%64) *
       Octa.Squares.chebE (.var b) ((e/64)%64) *
       Octa.Squares.chebE (.var c) ((e/4096)%64)) +
    series width a b c n (x/2^width) (e/262144)

def term (t : T) (a : Assigned) : R :=
  let h := a.term.data
  ⟨Rank.Zonal.const h.constant + series h.width (which t a.i) (which t a.j) (which t a.k)
    h.size h.coefficients h.exponents, h.denominator, a.term.positive⟩

theorem series_eval (width : Nat) (a b c : A) (x y z : ℝ) (n d e : Nat) :
    (series width a b c n d e).value x y z =
    tail width (![x,y,z] a) (![x,y,z] b) (![x,y,z] c) n d e := by
  induction n generalizing d e with
  | zero => simp [series,tail,Expr.v_lit]
  | succ n ih =>
    simp only [series,tail,Expr.v_add,Expr.v_mul,Rank.Zonal.const_value,Octa.Squares.cheb_value,
      Expr.v_var,ih]

theorem indexed {t : T} {p : PairId} (h : has t p = true) (W : Certificate) (Y : Config) :
    arg W Y t (which t p) = W.argument Y p := by
  rw [arg,show key t (which t p) = p from beq_iff_eq.mp h]

theorem term_value (W : Certificate) (Y : Config) (t : T) (h : aligned t (W.line t) = true) :
    value W Y t (term t (W.line t)) = W.piece Y t := by
  simp only [aligned,Bool.and_eq_true] at h
  simp only [term,value,R.val,Expr.v_add,Rank.Zonal.const_value,series_eval,vec,
    indexed h.1.1,indexed h.1.2,indexed h.2,Certificate.piece,TerminalChebyshev.Row.eval]

#print axioms term_value
end
end T20.Chamber.Price.Tri
