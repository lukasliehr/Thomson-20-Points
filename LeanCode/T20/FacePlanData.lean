import T20.FacePlanPath
import T20.FaceRoot
import T20.FaceGraph
namespace T20.FacePlan
open FaceTile Routing
noncomputable section
structure Page where
  source : FaceQueue.Page
  offsets : Nat
  dirOffsets : Nat
  data : Nat
  dirs : Nat
def localIndex (p : Page) (i f : Nat) := 36*i+f
def slice (offsets payload idx : Nat) := let a := bytes offsets (4*idx) 4; let b := bytes offsets (4*(idx+1)) 4
  bytes payload a (b-a)
def faceRecord (p : Page) (i f : Nat) := slice p.offsets p.data (localIndex p i f)
def directory (p : Page) (i f : Nat) := slice p.dirOffsets p.dirs (localIndex p i f)
def tileId (d : Nat) (p : Position) :=
  let a := 1 <<< d
  (8^d-1)/7+(p.x*a+p.y)*a+p.z
def validBits : Nat := fileSlice% "work/face-queue/valid-tiles.bin" 0 37440
def positiveBits (d : Nat) (p : Position) := bytes validBits (64*(tileId d p)) 64
def tileOffset (dir d : Nat) (t : Position) := bytes dir (2*tileId d t) 2
def maskOff (atPos g : Nat) := atPos+3+65*g
def tag (recData off g : Nat) := bytes recData (maskOff off g) 1
def maskAt (recData off g : Nat) := bytes recData (maskOff off g+1) 64
def nGroups (recData off : Nat) := bytes recData (off+2) 1
def numericBits (recData off : Nat) := rangeOr (fun j => if 2 ≤ tag recData off j then maskAt recData off j else 0) (nGroups recData off)
def unpack (recData dir d : Nat) (t : Position) : Tile :=
  let off := tileOffset dir d t
  if off=0 then ⟨0,0⟩ else
  ⟨if 0<nGroups recData off ∧ tag recData off 0=0 then maskAt recData off 0 else 0,numericBits recData off⟩
def inputs (recData dir : Nat) : Input := ⟨unpack recData dir,positiveBits⟩
def bounds (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) : Cuts :=
  let a := bytes p.source.address (126*i+18) 108
  let graph := bytes p.source.address (126*i) 4
  let mesh := FaceGraph.row b (graph-b.block.first)
  let e (k : Axis) := FaceGraph.edge mesh (3*f.val+k.val)
  ⟨fun k => bytes a (2*e k) 1,fun k => bytes a (2*e k+1) 1⟩
def allCells := (1 <<< 512)-1
def rootPos : Position := ⟨0,0,0⟩
def depthFor (n : Nat) := if n=16 then 1 else if n=32 then 2 else 3
def pass (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) : Bool :=
  CAP.frcN (faceRecord p i f) fun r => CAP.frcN (directory p i f) fun dir =>
    let grid := bytes p.source.address (126*i+16) 1
    walk (inputs r dir) (bounds b p i f) (depthFor grid) 0 rootPos allCells
theorem location {b : FaceGraph.Bank} {p : Page} {i : Nat} {f : Fin 36} (h : pass b p i f=true)
    (path : Path) (root : path.pos 0=rootPos)
    (feas : ∀ t,t≤depthFor (bytes p.source.address (126*i+16) 1) →
      (allowed (positiveBits t (path.pos t)) (bounds b p i f) (8 <<< t) (path.pos t)).testBit (path.cell t).val=true) :
    ∃ t, t≤depthFor (bytes p.source.address (126*i+16) 1) ∧
       ((unpack (faceRecord p i f) (directory p i f) t (path.pos t)).priceMask).testBit (path.cell t).val=true := by
  have force {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
  simp only [pass,force] at h
  rw [←root] at h
  have start : allCells.testBit (path.cell 0).val=true := by
    simpa only [allCells,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using (path.cell 0).isLt
  obtain ⟨t,_,hi,bit⟩ := walk_sound _ _ _ 0 _ allCells h start (fun t _ ht => feas t (by simpa only [Nat.zero_add] using ht))
  exact ⟨t,by simpa only [Nat.zero_add] using hi,bit⟩
#print axioms location
end
end T20.FacePlan
