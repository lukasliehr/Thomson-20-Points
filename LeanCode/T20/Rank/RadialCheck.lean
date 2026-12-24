import CAP.Core.Force
import T20.Rank.RadialData
import CAP.Enum.ListSound
namespace T20.Rank.Radial
open CAP
noncomputable section
def D : ℤ := 4096
def denom : ℤ := 16*D^6
def ls (x : ℤ) : Nat → ℤ
  | 0 => 16*x*D^5
  | 1 => 8*(3*x^2-D^2)*D^4
  | 2 => 8*(5*x^3-3*x*D^2)*D^3
  | 3 => 2*(35*x^4-30*x^2*D^2+3*D^4)*D^2
  | 4 => 2*(63*x^5-70*x^3*D^2+15*x*D^4)*D
  | _ => 231*x^6-315*x^4*D^2+105*x^2*D^4-5*D^6
def signed (raw k : Nat) : ℤ := let w : Nat := (raw >>> (64*k)) &&& (2^64-1)
  if w<2^63 then w else (w:ℤ)-2^64
def word (r : Fin 47) (j k : Nat) := signed (raw r) (7*j+k)
def rowOK (x : ℤ) (raw : Nat) (j : Nat) : Bool :=
  let z := signed raw (7*j)
  let A := 2*(D-x)
  0<A && 0≤z && z^2*A≤2^52*D && 2^52*D<(z+1)^2*A &&
    CAP.Enum.allBelow (fun l => let a := signed raw (7*j+(l+1)); let n := -(2^27)*ls x l
      a*denom≤n && n<(a+1)*denom) 6
def slab (r : Fin 47) (n : Nat) := CAP.frcN (raw r) fun w => CAP.Enum.allBelow (fun j =>
  rowOK (((128*r.val+j:Nat):ℤ)-D) w j) n
end
end T20.Rank.Radial
