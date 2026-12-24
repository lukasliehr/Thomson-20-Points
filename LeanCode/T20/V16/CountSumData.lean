import T20.V16.Gram
import T20.GeometryValDefs
import T20.GeometryValAccounting
noncomputable section
namespace T20.V16
structure Curve where
  lo : ℕ
  hi : ℕ
  prec : ℕ
  terms : List ℤ
  err : ℕ
  force : List ℤ
def Curve.arg (a : Curve) (t : ℝ) := (20000*(1+t)-a.lo-a.hi)/((a.hi-a.lo:ℕ):ℝ)
def Curve.approx (a : Curve) (t : ℝ) := Curves.seriesR a.terms (a.arg t)/2^a.prec
def Curve.linear (a : Curve) (t : ℝ) := Curves.seriesR a.force (a.arg t)/2^(a.prec+1)
def Curve.loss (a : Curve) : ℝ := a.err/2^a.prec
open Rank T20.Inner

def span (e : Bool) : V16.Span := if e then ⟨2736,7780⟩ else ⟨-10000,4550⟩
structure Side where
  e : Bool
  t : ℝ
def Side.normArg (s : Side) :=
  if s.e then (20000*s.t-10516)/5044 else (20000*s.t+5450)/14550
def Side.allowed (s : Side) := (span s.e).contains s.t
def chart (e : Bool) (x : ℝ) : Side := ⟨e,V16.arg (span e) x⟩
theorem arg_chart (e : Bool) (x : ℝ) : (chart e x).normArg = 2*x-1 := by
  cases e <;> norm_num [span,chart,Side.normArg,V16.arg,V16.width] <;> ring

def wideLeg (k : Fin 24) := Zonal.legendreBank ⟨k.val+1,by omega⟩
theorem wideLeg_den (k : Fin 24) : 0 < (wideLeg k).denominator :=
  let ⟨_,h⟩ := Zonal.bank_valid ⟨k.val+1,by omega⟩
  h.1
def wideSum (z : Fin 24 → ℝ) (t : ℝ) := ∑ k,z k ^ 2 * (wideLeg k).val t

abbrev Columns := List (List ℤ)
abbrev Split := Columns × Columns

def coeffs (P : Split) (e : Bool) (n : ℕ) : List ℤ :=
  (if e then P.2 else P.1).getD n []

def col (P : Split) (n : ℕ) (x : Side) : ℝ :=
  Curves.seriesR (coeffs P x.e n) x.normArg / 2^49

def sos (P : Split) (x : Side) : ℝ := ∑ n : Fin 13, col P n.val x ^ 2

theorem sos_nonneg (P : Split) (x : Side) : 0 ≤ sos P x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

structure Data where
  c : ℝ
  a : ℝ
  b : ℝ
  g : ℝ
  d : ℝ
  Z : List ℕ
  l₀ : ℝ
  l₁ : ℝ
  l₂ : ℝ
  l₃ : ℝ
  rad : Bool → Curve
  inv : Bool → Curve
  roots : List Split
  lowF : Split
  highF : Split
  commonF : Split
  spoke : List ℤ

def bit (x : Side) : ℝ := x.e.toNat
def nEdge (x y w : Side) : ℕ := x.e.toNat + y.e.toNat + w.e.toNat
def edgeSum (x y w : Side) : ℝ := bit x + bit y + bit w
def wedgeSum (x y w : Side) : ℝ := bit x*bit y + bit x*bit w + bit y*bit w
def triSum (x y w : Side) : ℝ := bit x*bit y*bit w

namespace Data

variable (D : Data)

def z : Fin 24 → ℝ := fun i => ((D.Z.getD i.val 0 : ℕ) : ℝ) / 2^49
def amp (m : Fin 17) (r : Fin 22) (x : Side) : ℝ :=
  col (D.roots.getD m.val ([],[])) r.val x

def lo := sos D.lowF
def hi := sos D.highF
def common := sos D.commonF

def kernel (x y w : Side) : ℝ :=
  ∑ m, ∑ r, D.amp m r x * D.amp m r y * Q m x.t y.t w.t

def pair (x : Side) : ℝ :=
  (D.rad x.e).approx x.t - (D.rad x.e).loss -
    2 * D.kernel x x ⟨false,1⟩ - 2 * wideSum D.z x.t

def bound (e : Bool) : ℝ :=
  (((D.rad e).force.map Int.natAbs).sum : ℕ) / (2:ℝ)^((D.rad e).prec+1)

def correction (x y w : Side) : ℝ :=
  (w.t - x.t*y.t) * (D.rad x.e).linear x.t * (D.inv y.e).approx y.t -
    D.bound x.e * (D.inv y.e).loss

def term (x y w : Side) : ℝ := D.kernel x y w - D.correction x y w

def mixed (x y w : Side) : ℝ :=
  D.term x y w + D.term y x w + D.term x w y + D.term w x y + D.term y w x + D.term w y x

def spokePrice (x : Side) := Curves.seriesR D.spoke x.normArg / 2^49

def tax (x y w : Side) : ℝ :=
  (2*(bit x-4)/18 + bit y + bit w) * D.lo x +
  (2*(7-bit x)/18 - bit y - bit w) * D.hi x +
  (2/18 - bit y*bit w) * bit x * (D.common x - D.spokePrice x)

def affine (x y w : Side) : ℝ :=
  (D.a*edgeSum x y w/18 + D.b*triSum x y w + D.g*wedgeSum x y w + D.d/1140) / 2^49

def loss (n : ℕ) : ℝ :=
  (if n = 0 then D.l₀ else if n = 1 then D.l₁ else if n = 2 then D.l₂ else D.l₃) / 10^9

def credit (x y w : Side) : ℝ :=
  D.affine x y w + D.loss (nEdge x y w) -
    (D.tax x y w + D.tax y x w + D.tax w x y)

def slack (x y w : Side) : ℝ :=
  -D.c/2^49 + (D.pair x + D.pair y + D.pair w)/18 + D.credit x y w - D.mixed x y w

def Checked : Prop :=
  ∀ x y w : Side, x.allowed → y.allowed → w.allowed →
    0 ≤ 1 + 2*x.t*y.t*w.t - x.t^2 - y.t^2 - w.t^2 → 0 ≤ D.slack x y w

end Data
end T20.V16
