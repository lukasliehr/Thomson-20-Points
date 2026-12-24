import T20.FaceRootSharedLines
import T20.Independent12.Unrolled

namespace T20.FaceRoot.Rapid
open FaceTile Routing SharedLines
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
private theorem cache3 {α} (a : Axis → Nat) (k : (Axis → Nat) → α) :
    FaceSparse.Sliced.cache3 a k = k a := by
  simp only [FaceSparse.Sliced.cache3,frcE]
  apply congrArg k
  funext x; fin_cases x <;> rfl

private theorem profile_value (v : Nat) (bound : ℤ) (a : Axis) (q : Bin) (b : Bool) :
    FaceBanks.Sliced.field (profileRow v a) q.val b=(inputFace v bound).line a q b := by
  apply congrArg FaceQueue.signed64
  change FaceWordBinding.readBits (FaceWordBinding.readBits v (8*(120+128*a.val)) (8*128)) (8*(8*(2*q.val+b.toNat))) (8*8)=_
  have qb := q.isLt;have inc : b.toNat≤1 := by cases b <;> decide
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega)]
  apply congrArg (fun start => FaceWordBinding.readBits v start (8*8));omega

theorem patch (v : Nat) (bound : ℤ) :
    FaceWide.Fast.patched (inputFace v bound) (profileRow v) = inputFace v bound := by
  have eq : (fun a q b => FaceSparse.Sliced.limb (profileRow v a) q b) =
      (inputFace v bound).line :=
    funext fun a => funext fun q => funext fun b => profile_value v bound a q b
  rw [FaceWide.Fast.patched,eq]

def fast (data v : Nat) (bound : ℤ) :=
  FaceWide.Unrolled.packGroups (parts data) fun gs =>
  FaceSparse.Sliced.cache3 (profileRow v) fun ls =>
    FaceWide.Fast.calculate (inputFace v bound) ls FaceWide.fastN8X0Y0Z0 gs

def groups (data v : Nat) (bound : ℤ) :=
  fast data v bound || FaceWide.Root.groups data (inputFace v bound)

theorem from_groups {data v bound} (h : groups data v bound = true) :
    FaceWide.Root.groups data (inputFace v bound) = true := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · simp only [fast,FaceWide.Unrolled.packGroups_eq,cache3] at a
    rw [FaceWide.Root.groups,packGroups_eq]
    have valid := FaceWide.Fast.calculate_ok a
    rw [patch] at valid
    exact valid
  · exact a

def face (p : BatchPage) (i : Nat) (s : Seed) (lines : Nat) (f : Fin 36) :=
  CAP.frcN (faceNo i f) fun k =>
  CAP.frcN (start p.data k) fun a => CAP.frcN (start p.data (k+1)) fun b =>
  CAP.frcN (bytes p.data.masks a (b-a)) fun gs => CAP.frcN (profile p.data i f) fun v =>
  Pair.forceInt (fee p.data i f) fun bound =>
    let F := inputFace v bound
    (0<bytes gs 0 1 && bytes gs 0 1<31 && b==a+1+76*bytes gs 0 1 && groups gs v bound) &&
    (angleCap s f F && FaceEnum.all (lineMatch s lines f v)) && fastCoverage (parts gs) (FaceRate.record p.shape k)
def leaf (p : FaceHybrid.Data) (i : Nat) :=
  let s := FaceSparse.seed p.sparse i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun mesh => CAP.frcN (FaceSparse.leafLines p.sparse i) fun lines =>
    FaceEnum.all (face p.root i {s with root:=u,topology:=mesh} lines)

theorem face_ok {p i s lines f} (ok : face p i s lines f=true) :
    SharedLines.face p i s lines f=true := by
  simp only [face,SharedLines.face,frcE,Pair.forceInt_eq,Bool.and_eq_true_iff] at ok ⊢
  exact ⟨⟨⟨ok.1.1.1,from_groups ok.1.1.2⟩,ok.1.2⟩,ok.2⟩

theorem accepted (p : FaceHybrid.Data) (i : Nat)
    (same : atSeed p.root.graph p.root.data i=FaceSparse.seed p.sparse i)
    (lines : FaceBanks.perLeaf p.sparse i 0=true) (ok : leaf p i=true) :
    ∀ f,verify p.root i f=true := by
  apply SharedLines.accepted p i same lines
  simp only [leaf,SharedLines.leaf,frcE,FaceEnum.all_spec] at ok ⊢
  exact fun f => face_ok (ok f)
#print axioms accepted
end
end T20.FaceRoot.Rapid
