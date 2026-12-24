import T20.FacePlanData
import T20.FaceTileAddress
import T20.FaceMeshLocation
namespace T20.FacePlan
open FaceTile FaceGraph FaceBinning
noncomputable section
def zoom (i : Fin 64) (d : Nat) := i.val*2^d/8
theorem halfZoom (i : Fin 64) (d : Nat) : zoom i (d+1)/2=zoom i d := by
  unfold zoom; rw [pow_succ,←Nat.mul_assoc,Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ (by decide : 0<2)]
def octOf (p : Position) : Fin 8 := ⟨4*(p.x%2)+2*(p.y%2)+p.z%2,by omega⟩
private theorem octs (p : Position) : octAxis (octOf p) 0=p.x%2 ∧ octAxis (octOf p) 1=p.y%2 ∧ octAxis (octOf p) 2=p.z%2 := by
  simp only [octAxis,octOf,if_pos,if_neg (by decide : (1:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1),↓reduceIte];omega
private theorem nums (x y z : Nat) :
    (index (number x y z) 0).val=x%8 ∧ (index (number x y z) 1).val=y%8 ∧ (index (number x y z) 2).val=z%8 := by
  have h := atTile x y z
  simp only [cubeIndex,position,if_pos,if_neg (by decide : (1:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1),↓reduceIte] at h
  omega
private theorem parents (x y z : Nat) : parentLane (octOf (position x y z)) (number x y z) = number (x/2) (y/2) (z/2) := by
  unfold parentLane
  rw [(octs _).1,(octs _).2.1,(octs _).2.2,(nums ..).1,(nums ..).2.1,(nums ..).2.2]
  change Fin.ofNat 512 (64*(4*(x/8%2)+x%8/2)+8*(4*(y/8%2)+y%8/2)+4*(z/8%2)+z%8/2) = _
  unfold number
  congr 1 <;> omega
private theorem next (x y z : Nat) : position x y z=nextPos (position (x/2) (y/2) (z/2)) (octOf (position x y z)) := by
  simp only [nextPos,(octs _).1,(octs _).2.1,(octs _).2.2,position,Position.mk.injEq];omega
def ray (x y z : Fin 64) : Path where
  pos d := position (zoom x d) (zoom y d) (zoom z d)
  cell d := number (zoom x d) (zoom y d) (zoom z d)
  oct d := octOf (position (zoom x (d+1)) (zoom y (d+1)) (zoom z (d+1)))
  desc d := by simpa only [halfZoom] using next (zoom x (d+1)) (zoom y (d+1)) (zoom z (d+1))
  lane d := by simpa only [halfZoom] using parents (zoom x (d+1)) (zoom y (d+1)) (zoom z (d+1))
theorem starts (x y z : Fin 64) : (ray x y z).pos 0=rootPos := by
  simp only [ray,rootPos,position,zoom,pow_zero,mul_one,Position.mk.injEq];omega
theorem zoom_level (d : Level) (x : Fin 64) : zoom x d.val=lower d x := by
  revert d x; decide +kernel
def physicalRay {m : Mesh} (ok : FaceGraph.check m=true) {Y : CaseGeometry.Label → V} (h : CaseGeometry.Hull m.mask Y) (f : Facet) :=
  ray (addresses ok h (edgeAt m f 0)) (addresses ok h (edgeAt m f 1)) (addresses ok h (edgeAt m f 2))
theorem coordinate_on {m : Mesh} (ok : FaceGraph.check m=true) {Y : CaseGeometry.Label → V} (h : CaseGeometry.Hull m.mask Y) (f : Facet) (d : Level) (a : Fin 3) :
    let ray := physicalRay ok h f
    cubeIndex (ray.pos d.val) (ray.cell d.val) a = axisBin ok h f d a := by
  let A := fun j => addresses ok h (edgeAt m f j)
  have v := atTile (zoom (A 0) d.val) (zoom (A 1) d.val) (zoom (A 2) d.val)
  fin_cases a
  · exact v.1.trans (zoom_level _ _)
  · exact v.2.1.trans (zoom_level _ _)
  · exact v.2.2.trans (zoom_level _ _)
#print axioms coordinate_on
end
end T20.FacePlan
