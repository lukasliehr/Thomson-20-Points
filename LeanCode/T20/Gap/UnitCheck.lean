import T20.Gap.Unit
import T20.SepBernTransfer
import T20.SepBernBox
namespace T20.Gap.Unit
open CAP CAP.Bernstein T20.Bern
noncomputable section

def fitsRoot (P : Params) : Bool :=
  Nat.ble 1 P.V && Nat.ble P.n P.V && Nat.ble P.th 1 && Nat.ble 1 P.q1 &&
  Nat.ble 1 P.q2 && Nat.ble 1 P.q3 &&
  Nat.blt (rootBound P) (Nat.shiftLeft 1 (Nat.sub P.V 1)) && fits P

def below (P : Params) (a : ℕ) :=
  CAP.UniPos.geTest P.V (cube P.n) (Nat.mul P.A (binomJ P)) a

def transfer (P : Params) (r : Compression) (neg data x : ℕ) : Bool :=
  let pos := asc3 P data
  below P pos &&
    dominates P r (Nat.add pos (Nat.sub (Nat.mul P.A (binomJ P)) neg)) x

theorem checked {P : Params} {r : Compression} {neg data x : ℕ} (std : Standard P)
    (fits : fitsRoot P = true) (ok : dataOk P data = true)
    (eq : asc3 P (bias P) = neg) (hi : below P neg = true)
    (tested : transfer P r neg data x = true) :
    rootOk P data = true ∧ dominates P r (rootX P data) x = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp tested
  have p := rootP_unit std ok
  have q := (rootN_unit std ok).trans eq
  constructor
  · change below P (asc3 P data) = true at left
    unfold below at left hi
    rw [rootOk,p,q,ok,left,hi]
    simpa only [fitsRoot,Bool.and_true] using fits
  · rw [rootX,p,q]
    exact right

theorem sign {P : Params} {r : Compression} {X Y x y : ℕ} (pre : Pre P)
    (cap : Capacity P r)
    (px : rootOk P X = true ∧ dominates P r (rootX P X) x = true)
    (py : rootOk P Y = true ∧ dominates P r (rootX P Y) y = true)
    (safe : Safe (slim P r) x y)
    (std : Standard P) : Bern.Sign P X Y := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,_⟩ := std
  intro x y z mx my mz det
  apply parts_sound P X Y px.1 py.1 (expand_safe pre cap px.2 py.2 safe) x y z
    _ _ _ _ _ _ det <;> simp [a,b,c,d,e,f,g,h,i,j,k,l,mx.1,mx.2,my.1,my.2,mz.1,mz.2]
#print axioms checked
#print axioms sign
end
end T20.Gap.Unit
