import T20.OctaSquareKernel
import T20.OctaRootExpansion
import T20.OctaEdgeRoutes

namespace T20.Octa.TripleExpansion
open Separation.Poly FactorPolynomial CaseGeometry WsosData Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def X (i : Nat) : Expr := .var (if i=0 then 0 else if i=1 then 1 else 2)
def intFraction (e : Expr) (d : Nat) : Form := ⟨e,d+1,Nat.zero_lt_succ d⟩
def frac (e : Expr) (d : Nat) : Form := intFraction e (d-1)
def I := FactorPolynomial.integer
def C := FactorPolynomial.rat
def plus := FactorPolynomial.plus
def sub := FactorPolynomial.sub
def mul := FactorPolynomial.mul
def sq (a : Form) := mul a a
def mono (x : Expr) (n : Nat) : Expr := x^n

def edge (t : Fin 1140) (a : Nat) : Fin 20 × Fin 20 := axisPair t a
def vert (t : Fin 1140) (a : Nat) : Fin 20 :=
  if a=0 then (coords t).1 else if a=1 then (coords t).2.1 else (coords t).2.2
def physical (t : Fin 1140) (a : Nat) : Form :=
  let e := edge t a
  let r := data e.1 e.2
  plus (C ((r.lo+r.hi)/2)) (mul (C ((r.hi-r.lo)/2)) (frac (X a) 1))

def share (t : Fin 1140) (a : Nat) : Form :=
  let e := edge t a
  let id := ShareData.ids[20*TerminalDomain.pairIndex e.1 e.2 + (vert t (2-a)).val]!
  let word := ShareData.vectors[id]!
  frac (Squares.totalE (fun n => Rank.Zonal.const (sdig 64 word n) * Squares.chebE (X a) n) 11) (2^46)

def sigma (r b : Nat) (t : Fin 1140) : Form :=
  let B := (banks[r]!)[b]!
  let d := 2*B.d
  let q := d+1
  let A := (WsosPolys.rows[r]!)[b]!
  let v := fun a => X (sourceAxis t a)
  frac (Squares.totalE (fun k => Squares.totalE (fun j => Squares.totalE (fun i =>
      let c := (CAP.slot 128 A (i+q*(j+q*k)):Int)-2^111
      if c=0 then .lit 0 else Rank.Zonal.const c * (mono (v 0) i * mono (v 1) j * mono (v 2) k))
      q) q) q) (2^56)

def gramDet (u v w : Form) :=
  sub (plus (I 1) (mul (I 2) (mul u (mul v w)))) (plus (sq u) (plus (sq v) (sq w)))

def weight (w : Nat) (t : Fin 1140) : Form :=
  let a := physical t 0
  let b := physical t 1
  let c := physical t 2
  let d := gramDet a b c
  if w=0 then I 1 else if w=1 then d else if w=2 then
    let h := (798/1000:ℚ)
    sub d (mul (C (2*h^2/(1-h^2))) (mul (sub (I 1) a) (mul (sub (I 1) b) (sub (I 1) c))))
  else if w<6 then plus (I 1) (frac (X (sourceAxis t (w-3))) 1)
  else sub (I 1) (frac (X (sourceAxis t (w-6))) 1)

def edgeWeight (r a : Nat) : Form :=
  let e := (FactorData.edgeForms[r]!).2.2.2.2
  frac (Squares.totalE (fun c => let v := Squares.totalE (fun f =>
    Rank.Zonal.const (sdig 64 e.2.2 (e.2.1*f+c))*Squares.chebE (X a) f) e.1; v*v) e.2.1) (2^86)

def edgeTerm (t : Fin 1140) (e : Nat × Nat) : Form :=
  let (r,a) := e
  let p := physical t a
  let u := physical t ((a+1)%3)
  let v := physical t ((a+2)%3)
  let w := sub (sub (plus (I 1) p) u) v
  mul (edgeWeight r a) (plus (sub w (mul (C (1/3)) (sq w))) (mul (C (1/16)) (sq (sub u v))))

def qkernel (u v w : Form) : Nat → Form
  | 0 => I 1
  | 1 => sub w (mul u v)
  | n+2 => sub (mul (I 2) (mul (sub w (mul u v)) (qkernel u v w (n+1))))
      (mul (mul (sub (I 1) (sq u)) (sub (I 1) (sq v))) (qkernel u v w n))

def select (i : Fin 20) (k : Fin 6) (a : Fin 20) : List Nat :=
  (List.range FactorData.roots[rootBlock i k]!.size).filter (EndpointRoot.enabled i k a ·)

def econtrib (l : List Nat) (f : Nat → Expr) : Expr := l.foldr (fun j p => f j+p) (.lit 0)

def beta (i a b : Fin 20) (k : Fin 6) (α β : Nat) : Form :=
  frac (econtrib (select i k a) fun f => econtrib (select i k b) fun g =>
    Rank.Zonal.const (FactorDot.proposed (RootGram.matrices (RootExpansion.blockId i k)) f g) *
       (Squares.chebE (X α) (RootExpansion.deg i k f) * Squares.chebE (X β) (RootExpansion.deg i k g))) (2^56)

def rooted (t : Fin 1140) (idx : Nat) : Form :=
  let root := vert t idx
  let a := vert t (if idx=0 then 1 else 0)
  let b := vert t (if idx=2 then 1 else 2)
  let α := if idx=2 then 1 else 0
  let β := if idx=0 then 1 else 2
  let γ := 3-α-β
  FactorPolynomial.sum (fun n => mul (qkernel (physical t α) (physical t β) (physical t γ) n)
      (beta root a b (Fin.ofNat 6 n) α β)) 6

def residualExpr (t : Fin 1140) : Form :=
  let R := coeffTable[rowId t]!
  let r := (role t).2.2.2.2
  let q := fun i => R.exponents >>> (18*i)
  let term := fun i => Rank.Zonal.const (TerminalChebyshev.slot R.width (R.coefficients >>> (R.width*i))) *
    (Squares.chebE (X r.1) (q i%64) * Squares.chebE (X r.2.1) (q i/64%64) * Squares.chebE (X r.2.2) (q i/4096%64))
  frac (Rank.Zonal.const R.constant + Squares.totalE term R.size) R.denominator

def rhs (t : Fin 1140) : Form :=
  let src := (sourceRole t).1
  let S := FactorPolynomial.sum (fun b => mul (weight ((banks[src]!)[b]!).w t) (sigma src b t)) (banks[src]!).size
  let E := attachments[t.val]!.foldr (fun e b => plus (edgeTerm t e) b) (I 0)
  let Q := FactorPolynomial.sum (rooted t) 3
  sub (sub (sub (FactorPolynomial.sum (share t) 3) (mul (I 2) Q)) E) S

def check (t : Fin 1140) : Bool := FactorPolynomial.equal 10 1200 (rhs t) (residualExpr t)

end
end T20.Octa.TripleExpansion
