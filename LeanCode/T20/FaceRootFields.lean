import T20.FaceRoot
import T20.FaceControlColumns
import T20.FaceGraph
import T20.FaceTileFactors
namespace T20.FaceRoot
open FaceTile Routing
noncomputable section
def graphIndex (p : Page) (i : Nat) := bytes p.source.address (126*i) 4
def atSeed (b : FaceGraph.Bank) (p : Page) (i : Nat) : Seed :=
  let g := graphIndex p i
  let m := FaceGraph.row b (g-b.block.first)
  let off := bytes p.source.address (126*i+4) 4-b.block.faceStart
  let code := bytes b.block.faceData (off+1) 1
  let d := bytes b.block.faceData (off+2) 1
  let len := 2+((if code<4 then 736 else 952)*(d+2)+7)/8
  ⟨m.mask,g,bytes p.source.address (126*i+16) 1,bytes b.block.faceData (off+1) len,m.faces,fun _ => 0,fun _ => 0,fun _ => 0⟩

def angleOK (s : Seed) (f : Fin 36) (face : Face) := decide
  ((∀ a, face.mu a = weight s (500+third s f a)) ∧
   ∀ k, let v := weight s (736+4*edgeId s f (k.val/4)+k.val%4)
        0 ≤ v ∧ v ≤ 2^26 ∧ face.lam k = v)
def affineOK (s : Seed) (f : Fin 36) (face : Face) :=
  decide (∀ a : Axis, freeze (fun k : Fin 11 => originals s f a k.val) (fun z =>
    FaceControl.check FaceControl.bank8 z (fun q v => face.line a (Fin.ofNat 8 q) v)) = true)
def fieldsCheck (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) :=
  let s := atSeed b p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top =>
  CAP.frcN (profile p i f) fun coeffs => Pair.forceInt (fee p i f) fun threshold =>
  let prep := {s with root:=u,topology:=top}
  let face := inputFace coeffs threshold
  angleOK prep f face && affineOK prep f face
private theorem frcEq {α} (z : Nat) (F : Nat → α) : CAP.frcN z F=F z := rfl

theorem source_fields {b : FaceGraph.Bank} {p : Page} {i : Nat} {f : Fin 36} (h : fieldsCheck b p i f=true) :
    let s := atSeed b p i
    let F := inputFace (profile p i f) (fee p i f)
    angleOK s f F = true ∧ ∀ a : Axis,
    FaceControl.check FaceControl.bank8 (fun k => originals s f a k.val) (fun q v => F.line a (Fin.ofNat 8 q) v) = true := by
  simp only [fieldsCheck,frcEq,Pair.forceInt_eq,Bool.and_eq_true_iff,affineOK,freeze_eq,decide_eq_true_eq] at h
  exact h

theorem endpoint_controls {b : FaceGraph.Bank} {p : Page} {i : Nat} {f : Fin 36} (h : fieldsCheck b p i f=true) (a : Axis) (q : Fin 8) (k : Fin 7) :
    let z := fun l : Fin 11 => originals (atSeed b p i) f a l.val
    let L := (inputFace (profile p i f) (fee p i f)).line a q
    (((6-k.val:Nat):ℤ)*L false+(k.val:ℤ)*L true)*262144 ≤ 6*((∑ l,z l*FacePilot.signed (FaceEdge.raw (Fin.ofNat 120 q.val)) 64 (11*k.val+l.val))-FaceControl.loss z) := by
  have h := FaceControl.controls _ FaceControl.data8 _ _ ((source_fields h).2 a) q k
  simpa only [show Fin.ofNat 8 q.val=q from Fin.ext (Nat.mod_eq_of_lt q.isLt),FaceControl.bank8,Nat.zero_add] using h
#print axioms endpoint_controls
end
end T20.FaceRoot
