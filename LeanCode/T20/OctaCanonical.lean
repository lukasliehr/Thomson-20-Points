import T20.OctaProbeWidths
import T20.OctaShape
namespace T20.Octa.Canonical
open Shapes Separation.Poly
open FactorPolynomial (Form equal_sound)
open TripleExpansion (X I C plus sub mul sq frac qkernel gramDet)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def physical (S : Shape) (a : Nat) : Form :=
  let d := S.pairs[a]!
  plus (C ((d.1+d.2.1)/2)) (mul (C ((d.2.1-d.1)/2)) (frac (X a) 1))
def share (S : Shape) (a : Nat) : Form :=
  let row := ShareData.vectors[S.pairs[a]!.2.2]!
  frac (Squares.totalE (fun n => Rank.Zonal.const (sdig 64 row n)*Squares.chebE (X a) n) 11) (2^46)

def weight (S : Shape) (w : Nat) : Form :=
  let u := physical S 0
  let v := physical S 1
  let z := physical S 2
  if w=0 then I 1 else if w=1 then gramDet u v z else if w=2 then
    let h := (798/1000:ℚ)
    sub (gramDet u v z) (mul (C (2*h^2/(1-h^2))) (mul (sub (I 1) u) (mul (sub (I 1) v) (sub (I 1) z))))
  else if w<6 then plus (I 1) (frac (X S.axes[w-3]!) 1)
  else sub (I 1) (frac (X S.axes[w-6]!) 1)

/-- Evaluate the proposed monomial coefficient array in the bank's original axis order. -/
def sigma (S : Shape) (b : Nat) : Form :=
  let B := (WsosData.banks[S.bank]!)[b]!
  let q := 2*B.d+1
  let a := (WsosPolys.rows[S.bank]!)[b]!
  let x := fun n => X S.axes[n]!
  frac (Squares.totalE (fun k => Squares.totalE (fun j => Squares.totalE (fun i =>
    let c := (CAP.slot 128 a (i+q*(j+q*k)):Int)-2^111
    if c=0 then .lit 0 else Rank.Zonal.const c * ((x 0)^i*(x 1)^j*(x 2)^k)) q) q) q) (2^56)

def G (k j : Nat) (g : GramRun) : ℤ :=
  if k=0 then (if j=0 then (g.1:ℤ)-2^79 else sdig 80 g.2 (j-1)) else sdig 80 g.2 j

def beta (S : Shape) (root k α β : Nat) : Form :=
  let g := (S.kernels[root]!)[k]!
  let n := 6-k
  frac (Squares.totalE (fun i => Squares.totalE (fun j =>
    Rank.Zonal.const (G k j g[i]!) * (Squares.chebE (X α) i * Squares.chebE (X β) j)) n) n) (2^56)

def rooted (S : Shape) (root : Nat) : Form :=
  let α := if root=2 then 1 else 0
  let β := if root=0 then 1 else 2
  let γ := 3-α-β
  FactorPolynomial.sum (fun k => mul (qkernel (physical S α) (physical S β) (physical S γ) k)
    (beta S root k α β)) 6

def edgeWeight (r : Side) : Form :=
  let a := r.1
  let n := r.2.1
  let m := r.2.2.1
  let word := r.2.2.2
  frac (Squares.totalE (fun c => let z := Squares.totalE (fun f =>
    Rank.Zonal.const (sdig 64 word (m*f+c))*Squares.chebE (X a) f) n; z*z) m) (2^86)

def edgeTerm (S : Shape) (e : Side) : Form :=
  let a := e.1
  let u := physical S a
  let v := physical S ((a+1)%3)
  let w := physical S ((a+2)%3)
  let v₀ := sub (sub (plus (I 1) u) v) w
  mul (edgeWeight e) (plus (sub v₀ (mul (C (1/3)) (sq v₀))) (mul (C (1/16)) (sq (sub v w))))

def rhs (S : Shape) : Form :=
  let B := WsosData.banks[S.bank]!
  let W := FactorPolynomial.sum (fun i => mul (weight S B[i]!.w) (sigma S i)) B.size
  let E := S.sides.foldr (fun e z => plus (edgeTerm S e) z) (I 0)
  sub (sub (sub (FactorPolynomial.sum (share S) 3) (mul (I 2) (FactorPolynomial.sum (rooted S) 3))) E) W

def remainder (S : Shape) : Form :=
  let R := coeffTable[S.residual]!
  let q := fun i => R.exponents >>> (18*i)
  let term := fun i => Rank.Zonal.const (TerminalChebyshev.slot R.width (R.coefficients >>> (R.width*i))) *
      (Squares.chebE (X 0) (q i%64) * Squares.chebE (X 1) (q i/64%64) * Squares.chebE (X 2) (q i/4096%64))
  frac (Rank.Zonal.const R.constant + Squares.totalE term R.size) R.denominator

def check (S : Shape) := FactorPolynomial.equal 10 widths[S.residual]! (rhs S) (remainder S)
theorem check_sound {S : Shape} (h : check S = true) (x y z : ℝ) :
    FactorPolynomial.val (rhs S) x y z = FactorPolynomial.val (remainder S) x y z := equal_sound h x y z

end
end T20.Octa.Canonical
