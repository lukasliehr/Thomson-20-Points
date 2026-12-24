import T20.FaceSparseSlice
import T20.FaceBankCheck
namespace T20.FaceBanks.Sliced
open FaceTile Routing Finset
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
def arm (s : Seed) (f : Fin 36) (a : Axis) (n : Nat) := (2*edgeId s f a+sign s f a)*(2*s.grid-8)+(n-8)
def field (v q : Nat) (b : Bool) := FaceQueue.signed64 (bytes v (8*(2*q+b.toNat)) 8)
theorem field_eq (s : Seed) (w : Nat) (f : Fin 36) (a : Axis) (n q : Nat) (b : Bool) (hq : q<n) :
    field (bytes w (16*arm s f a n) (16*n)) q b = FaceSparse.endpoint s w f a n q b := by
  apply congrArg FaceQueue.signed64
  change FaceWordBinding.readBits (FaceWordBinding.readBits w (8*(16*arm s f a n)) (8*(16*n))) (8*(8*(2*q+b.toNat))) (8*8)=_
  have inc : b.toNat≤1 := by cases b <;> decide
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega)]
  apply congrArg (fun start => FaceWordBinding.readBits w start (8*8))
  unfold arm;omega
def withRows {α} (s : Seed) (w : Nat) (f : Fin 36) (a : Axis) (n : Nat) (k : (Nat → Bool → ℤ) → α) :=
  CAP.frcN (bytes w (16*arm s f a n) (16*n)) fun short =>
  k (fun q b => if q<n then field short q b else FaceSparse.endpoint s w f a n q b)
theorem rows_eq {α} (s w f a n) (k : (Nat → Bool → ℤ) → α) : withRows s w f a n k=k (FaceSparse.endpoint s w f a n) := by
  simp only [withRows,frcE];apply congrArg k;funext q b;by_cases h : q<n
  · rw [if_pos h,field_eq _ _ _ _ _ _ _ h]
  · rw [if_neg h]
def test (d : Fin 4) (z : Fin 11 → ℤ) (L : Nat → Bool → ℤ) :=
  let n := (bank d).bins
  decide (FaceEnum.sumF (fun k => |z k|) ≤12*(2:ℤ)^28) &&
    CAP.Enum.allBelow (fun q => (L q false).natAbs ≤2^45 && (L q true).natAbs ≤2^45) n &&
    Pair.forceInt ((2^70*units d)+6*(FaceEnum.sumF (fun k => FaceGuarded.product (z k) (columns d k))-
      (6*2^26-FaceEnum.sumF (fun k => min 0 (z k)))*units d)-262144*(FaceRoot.Control.low*ep n L false+FaceRoot.Control.high*ep n L true)) (fun v => FaceMask.passed v (units d).toNat)
theorem test_eq (d z L) : test d z L=FaceBanks.check d z L := by simp only [test,check,FaceGuarded.product_eq]
def face (s : Seed) (lines : Nat) (f : Fin 36) (d : Fin 4) :=
  FaceEnum.all (fun a : Axis => freeze (fun k : Fin 11 => originals s f a k.val) fun z =>
    withRows s lines f a (8 <<< d.val) (test d z))
theorem face_eq (s lines f d) : face s lines f d=perFace s lines f d := by simp only [face,perFace,rows_eq,test_eq]
def leaf (p : FaceSparse.Page) (i : Nat) :=
  let s := FaceSparse.seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top => CAP.frcN (FaceSparse.leafLines p i) fun lines =>
  FaceEnum.all (fun d : Fin 4 => if FacePlan.depthFor s.grid<d.val then true else FaceEnum.all (fun f => face {s with root:=u,topology:=top} lines f d))
theorem leaf_eq (p i) : leaf p i=FaceEnum.all (FaceBanks.perLeaf p i) := by
  change leaf p i=FaceEnum.all (fun d => FaceBanks.perLeaf p i d)
  simp only [leaf,perLeaf,frcE,face_eq]
theorem accepted {p i} (h : leaf p i=true) : FaceEnum.all (perLeaf p i)=true := (leaf_eq p i).symm.trans h
#print axioms accepted
end
end T20.FaceBanks.Sliced
