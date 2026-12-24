import T20.FaceTileAddress
import T20.Leaf00001TileComplete
import T20.FaceTileLayer8
import T20.FaceTileLayer16
namespace T20.FaceTile.Leaf00001
noncomputable section
open FaceTile
noncomputable def cuts : Nat := fileSlice% "work/face-queue/addresses.bin" 144 108
def table (n : Nat) := if n=8 then layer8 else layer16
def mark (f : Fin 36) (n x y z : Nat) := (tileSet f).any fun q =>
  q.level==n && q.which==f && q.loc.x==x/8 && q.loc.y==y/8 && q.loc.z==z/8 &&
  q.groups.any fun g => selected g.mask (number x y z)
def cover (f : Fin 36) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,x,y,z => !(possible (table n) seed f cuts n x y z) || mark f n x y z
  | fuel+1,n,x,y,z => !(possible (table n) seed f cuts n x y z) || mark f n x y z ||
      decide (∀ c : Corner, cover f fuel (2*n) (2*x+(c.val.testBit 0).toNat) (2*y+(c.val.testBit 1).toNat) (2*z+(c.val.testBit 2).toNat) = true)
def rootCover (f : Fin 36) := ∀ x y z : Fin 8, cover f 1 8 x y z=true
end
end T20.FaceTile.Leaf00001
