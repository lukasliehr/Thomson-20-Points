import T20.FaceCell
import T20.FacePilotData

namespace T20.FacePilot
noncomputable section
open Data
set_option maxRecDepth 20000
set_option maxHeartbeats 0
abbrev A := Fin 3
abbrev N := Fin 8
def slot (raw width ix : Nat) : Nat := (raw >>> (ix*width)) % (2^width)
def signed (raw width ix : Nat) : ℤ := let v := slot raw width ix; if v < 2^(width-1) then v else (v:ℤ)-(2:ℤ)^width
def degree : Nat := slot rawLeaf 8 1
def code : Nat := slot rawLeaf 8 0
def weight (i : Nat) : ℤ :=
  if i ≥ (if code < 4 then 736 else 952) then 0 else
  let w := degree+2
  let q : Nat := if i<500 then 21 else if i<520 then 26 else if i<736 then 28 else 26
  ((slot (rawLeaf >>> 16) w i : ℤ) - (2:ℤ)^(w-1)) * (2:ℤ)^(q-degree)
def edge (i j : Nat) : Bool :=
  let u := min i j; let v := max i j; let t := v*(v-1)/2+u
  decide (i≠j) && ((slot key 8 (1+t/6)-63).testBit (5-t%6))
def edges : List (Nat × Nat) := (List.range 20).flatMap fun i => ((List.range 20).filter fun j => decide (i<j) && edge i j).map fun j => (i,j)
def faces : List (Nat × Nat × Nat) := (List.range 20).flatMap fun i => (List.range i).flatMap fun j => ((List.range j).filter fun k => edge i j && edge i k && edge j k).map fun k => (i,j,k)
def ends (a : A) : Nat × Nat := let u := tri (a+1); let v := tri (a+2); (min u v,max u v)
theorem binding : slot key 8 0=83 ∧ code%4=1 ∧ code<8 ∧ 8≤degree ∧ degree≤21 ∧ edges.length=54 ∧ faces.length=36 ∧ faces.head?=some (tri 0,tri 1,tri 2) ∧ ∀ a : A, edges[edgeId a]?=some (ends a) := by decide +kernel
def total (f : Nat → ℤ) : Nat → ℤ | 0 => 0 | n+1 => total f n+f n
def ranks : List Nat := [0,9,12,16,19,21,25]
def column (a : A) (k : Nat) : ℤ :=
  if k=0 then (2:ℤ)^28 else if k≤6 then
    let st := ranks.getD (k-1) 0
    let n := ranks.getD k 0-st
    let ij := ends a
    total (fun t => weight ((st+t)*20+ij.1)*weight ((st+t)*20+ij.2)) n / 16384
  else -weight (520+4*edgeId a+(k-7))
def storedLine (a : A) (x : N) (hi : Bool) := signed lines 64 ((a.val*8+x.val)*2+hi.toNat)
theorem lineNorm : ∀ a : A, total (fun k => |column a k|) 11 ≤ 12*(2:ℤ)^28 := by decide +kernel
def cCol (a : A) (k : Nat) := signed cols 64 (11*a.val+k)
def cBern (a : A) (x : N) (b : Nat) := signed bernV 64 ((8*a.val+x.val)*7+b)
def cLoss (a : A) := 6*(2:ℤ)^26-total (fun k => min 0 (cCol a k)) 11
def tabBern (a : A) (x : N) (b : Nat) := (total (fun k => signed (leg x) 64 (11*b+k)*cCol a k) 11-cLoss a)/262144
def cAdjust (a : A) (x : N) := (List.range 5).foldl (fun s q => let k := q+1; min s (Int.tdiv (6*cBern a x k-((6-k:Nat):ℤ)*cBern a x 0-(k:ℤ)*cBern a x 6-5) 6)) (0:ℤ)

theorem columnsOk : ∀ (a : A) (k : Fin 11), cCol a k.val=column a k.val := by decide +kernel
theorem bernOk : ∀ (a : A) (x : N) (k : Fin 7), cBern a x k.val=tabBern a x k.val := by decide +kernel
theorem linesOk : ∀ (a : A) (x : N) (v : Bool), storedLine a x v = cBern a x (if v then 6 else 0)+cAdjust a x := by decide +kernel

def mu (a : A) := signed av 64 a.val
def lam (k : Fin 12) := signed av 64 (3+k.val)
theorem anglesOk : (∀ a : A, mu a=weight (500+tri a)) ∧ ∀ k : Fin 12, 0≤lam k ∧ lam k=weight (736+4*edgeId (Fin.ofNat 3 (k.val/4))+k.val%4) := by decide +kernel
def pickCoord (x y z : N) (a : A) : N := if a=0 then x else if a=1 then y else z
def nval (x y z i : N) (field : Nat) : ℤ :=
  let x0 := x.val+(i.val.testBit 0).toNat
  let y0 := y.val+(i.val.testBit 1).toNat
  let z0 := z.val+(i.val.testBit 2).toNat
  signed (node (Fin.ofNat 9 x0)) 32 ((y0*9+z0)*16+field)
def evalErr (x y z : N) (field : Nat) := signed (err x) 32 ((y.val*8+z.val)*19+field)
def goodAxis (a : A) (x : N) := decide (max 2 (slot lo 8 (edgeId a)) < (x.val+1)*8 ∧ x.val*8 < slot hi 8 (edgeId a))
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
end
end T20.FacePilot
