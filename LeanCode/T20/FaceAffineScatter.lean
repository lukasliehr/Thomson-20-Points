import T20.FaceAffineNetworkData
import T20.FaceAcrossLevels
import T20.FaceOctantNetwork
namespace T20.FaceBanks.Scatter
open FaceTile Routing
noncomputable section
def run (r : Nat) : Nat → Nat
  | 0 => r
  | k+1 => CAP.frcN (run r k) (Octants.mix (stages (Fin.ofNat 6 k)))
def pack (r : Nat) (b : Bool) := CAP.frcN (run (r >>> (64*b.toNat)) 6) fun u =>
  (u:ℤ)-((((u >>> 63) &&& ones:Nat):ℤ) <<< 64)
def smallRow (r : Nat) := ((r ^^^ (r >>> 1)) &&& signMask)==0
def test (d : Fin 4) (z : Fin 11 → ℤ) (r : Nat) :=
  decide (FaceEnum.sumF (fun k => |z k|) ≤12*(2:ℤ)^28) && smallRow r &&
    Pair.forceInt ((2^70*units d)+6*(FaceEnum.sumF (fun k => FaceGuarded.product (z k) (columns d k))-
      (6*2^26-FaceEnum.sumF (fun k => min 0 (z k)))*units d)-262144*(FaceRoot.Control.low*pack r false+FaceRoot.Control.high*pack r true))
      (fun v => FaceMask.passed v (units d).toNat)
def leaf (p : FaceSparse.Page) (i : Nat) :=
  let s := FaceSparse.seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun mesh => CAP.frcN (FaceSparse.leafLines p i) fun lines =>
  let actual := {s with root:=u,topology:=mesh}
  FaceEnum.all (fun f : Fin 36 => FaceEnum.all (fun a : Axis =>
    freeze (fun k : Fin 11 => originals actual f a k.val) fun z =>
    FaceEnum.all (fun d : Fin 4 => if FacePlan.depthFor s.grid<d.val then true else
      let n := 8 <<< d.val
      CAP.frcN (bytes lines (16*Sliced.arm actual f a n) (16*n)) (test d z))))
end
end T20.FaceBanks.Scatter
