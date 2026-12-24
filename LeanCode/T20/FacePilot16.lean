import T20.FacePilot
import T20.FacePilot16Data

namespace T20.FacePilot16
noncomputable section
open FacePilot (A signed slot total cCol cLoss mu lam)
open FacePilot.Data (lo hi edgeId)
open Data
abbrev N := Fin 16
set_option maxRecDepth 25000
set_option maxHeartbeats 0
def storedLine (a : A) (x : N) (hi : Bool) := signed lines 64 ((a.val*16+x.val)*2+hi.toNat)
def cBern (a : A) (x : N) (b : Nat) := signed bernV 64 ((16*a.val+x.val)*7+b)
def tabBern (a : A) (x : N) (b : Nat) := (total (fun k => signed (leg x) 64 (11*b+k)*cCol a k) 11-cLoss a)/262144
def cAdjust (a : A) (x : N) := (List.range 5).foldl (fun s q => let k := q+1; min s (Int.tdiv (6*cBern a x k-((6-k:Nat):ℤ)*cBern a x 0-(k:ℤ)*cBern a x 6-5) 6)) (0:ℤ)

theorem bernOk : ∀ (a : A) (x : N) (k : Fin 7), cBern a x k.val=tabBern a x k.val := by decide +kernel
theorem linesOk : ∀ (a : A) (x : N) (v : Bool), storedLine a x v = cBern a x (if v then 6 else 0)+cAdjust a x := by decide +kernel

def pickCoord (x y z : N) (a : A) : N := if a=0 then x else if a=1 then y else z
def nval (x y z : N) (i : Fin 8) (field : Nat) : ℤ :=
  let x0 := x.val+(i.val.testBit 0).toNat
  let y0 := y.val+(i.val.testBit 1).toNat
  let z0 := z.val+(i.val.testBit 2).toNat
  signed (node (Fin.ofNat 17 x0)) 32 ((y0*17+z0)*16+field)
def evalErr (x y z : N) (field : Nat) := signed (err x) 32 ((y.val*16+z.val)*19+field)
def goodAxis (a : A) (x : N) := decide (max 2 (slot lo 8 (edgeId a)) < (x.val+1)*4 ∧ x.val*4 < slot hi 8 (edgeId a))
def active (x y z : N) : Bool := goodAxis 0 x && goodAxis 1 y && goodAxis 2 z && decide (0 ≤ evalErr x y z 0)
def cell (x y z : N) : FaceCell.Data where
  line := fun a => storedLine a (pickCoord x y z a)
  mu := mu
  lam := lam
  theta := fun i a => nval x y z i a.val
  cosine := fun i k => nval x y z i (4+k.val)
  support := fun i => nval x y z i 3
  pos := fun a => evalErr x y z (1+a.val)
  neg := fun a => evalErr x y z (4+a.val)
  dihed := fun k => evalErr x y z (7+k.val)
  supportErr := evalErr x y z 0
def test (x y z : N) := (!active x y z) || FaceCell.check (cell x y z) threshold

def coarse (x y z : Fin 8) := (!FacePilot.active x y z) || FaceCell.check (FacePilot.cell x y z) threshold
def child (x : Fin 8) (b : Bool) : Fin 16 := ⟨x.val*2+b.toNat, by cases b <;> simp_all <;> omega⟩
def refined (x y z : Fin 8) := coarse x y z || decide (∀ a b c : Bool, test (child x a) (child y b) (child z c) = true)
end
end T20.FacePilot16
