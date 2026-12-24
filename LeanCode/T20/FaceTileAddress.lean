import T20.FaceTileFactors
namespace T20.FaceTile
noncomputable section
def position (x y z : Nat) : Position := ⟨x/8,y/8,z/8⟩
def number (x y z : Nat) : Lane := Fin.ofNat 512 (64*(x%8)+8*(y%8)+z%8)
theorem atTile (x y z : Nat) :
    cubeIndex (position x y z) (number x y z) 0=x ∧ cubeIndex (position x y z) (number x y z) 1=y ∧
      cubeIndex (position x y z) (number x y z) 2=z := by
  have mx : 64*(x%8)+8*(y%8)+z%8<512 := by omega
  have xx : ((64*(x%8)+8*(y%8)+z%8)/64)%8=x%8 := by omega
  have yy : ((64*(x%8)+8*(y%8)+z%8)/8)%8=y%8 := by omega
  simp only [cubeIndex,position,number,index,Fin.val_ofNat,Nat.mod_eq_of_lt mx,if_pos,if_neg (by decide : (1:Axis)≠0),
    if_neg (by decide : (2:Axis)≠0),if_neg (by decide : (2:Axis)≠1),↓reduceIte,xx,yy]
  omega

def overlap (p : Seed) (f : Fin 36) (cuts n x y z : Nat) :=
  let coords : Axis → Nat := ![x,y,z]
  decide (∀ a : Axis, let c := coords a; let e := edgeId p f a
    max 2 (Routing.bytes cuts (2*e) 1) < (c+1)*(64/n) ∧ c*(64/n)<Routing.bytes cuts (2*e+1) 1)
def possible (l : Layer) (s : Seed) (f : Fin 36) (cuts n x y z : Nat) :=
  overlap s f cuts n x y z && 0≤readE l (position x y z) (number x y z) 0
end
end T20.FaceTile
