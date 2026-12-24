import T20.Chamber.Polynomial
import T20.V16.Signed
namespace T20.Chamber.Price.Circuit
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Rank.Zonal
noncomputable section

def baseR (D : Matrices) (i j : Label) (x t : R) :=
  R.nat 2 * R.sum (fun c => weight (D.center i) c * amp D i 0 j c x) (D.cols i 0) +
  sigma 6 (fun k => (R.nat 1 - t^2)^k.val *
    R.sum (fun c => (amp D i k j c x)^2) (D.cols i k))

def sharing (D : Matrices) (p : PairId) (i j : Label) (x : R) :=
  sigma 20 fun k => if k=i ∨ k=j then R.nat 0
    else sigma 11 fun a => weight (D.splits p k) a * cheb x a.val

def spherical (D : Matrices) (i j : Label) (t : R) :=
  R.nat 2 * sigma 18 fun n =>
    sigma 20 (fun c => weight (D.zones n i) c * weight (D.zones n j) c) * legR n t

def discrepancy (D : Matrices) (W : Certificate) (p : PairId) :=
  let (i,j) := endpoints p
  let x := R.onevar 0
  let t := interval (W.single p) x
  evalQ x (W.single p).data.K -
    (sharing D p i j x + baseR D i j x t + baseR D j i x t + spherical D i j t)

def pairBox : CAP.Bernstein.Params :=
  ⟨22,1536,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

def pairCheck (D : Matrices) (W : Certificate) (p : PairId) :=
  Separation.Poly.signedCheck pairBox 0 0 (discrepancy D W p).num

theorem vanishes {D : Matrices} {W : Certificate} {p : PairId} (ok : pairCheck D W p=true)
    (x : ℝ) : (discrepancy D W p).val x 0 0 = 0 := by
  have h := T20.Separation.Poly.check_sound (Separation.Poly.signed_sound ok) x 0 0
  rw [R.val,h]
  simp

#print axioms vanishes
end
end T20.Chamber.Price.Circuit
