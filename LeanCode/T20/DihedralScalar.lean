import T20.DihedralRoots
namespace T20.Dihedral.Scalar
def stop : Nat → Nat | 0 => 273608 | 1 => 425000 | 2 => 560000 | 3 => 675000 | _ => 778000
def knot (m i : Nat) := m*stop (i/m)+(i%m)*(stop (i/m+1)-stop (i/m))
structure Axis where
  low : ℤ
  high : ℤ
  radius : ℤ
def axis (m i : Nat) : Axis := ⟨knot m i,knot m (i+1),(rootWords (Fin.ofNat 65 ((i+1)*(16/m))):ℤ)+1⟩
def D (m : Nat) := (1000000:ℤ)*m
def E (m : Nat) := (504392:ℤ)*m
def H (m : Nat) := (778000:ℤ)*m
def Q : ℤ := 2^80
def width (x : Axis) := x.high-x.low
def lower (m : Nat) (x y z : Axis) := D m+x.low-y.high-z.high
def xnum (m n : Nat) (x y z : Axis) :=
  let L := lower m x y z
  let Z := H m-x.low
  let V := H m-(if 0 ≤ L then x.high else x.low)
  max 0 (D m*(2*n*Z^(n-1)-(n:ℤ)*(n-1:Nat)*V^(n-2)*L))*y.radius*z.radius
def ynum (m n : Nat) (x y z : Axis) :=
  (H m-x.low)^n*max 0 (4*(D m-y.low)-3*lower m x y z)*y.radius^5*z.radius
def numer (m n : Nat) (x y z : Axis) :=
  2^21*((width x)^2*xnum m n x y z*D m*Q^4+(width y)^2*ynum m n x y z+(width z)^2*ynum m n x z y)
def denom (m n : Nat) := D m^3*E m^n*Q^6
def check (m n : Nat) (x y z : Axis) (loss : ℤ) : Bool := decide (numer m n x y z ≤ loss*denom m n)
end T20.Dihedral.Scalar
