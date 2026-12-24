import T20.Independent12.Rapid
import T20.Quick.Coeff
/-! Root faces with every coefficient evaluated once, and seed weights named by
their vertex or edge number so that neighbouring faces share them. -/
namespace T20.Quick.Root
open T20 T20.FaceTile T20.Routing T20.FaceRoot T20.FaceRoot.SharedLines T20.FaceWide T20.Quick.Coeff
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

def fast (data v : Nat) (bound : ℤ) : Bool :=
  forced (inputFace v bound) fun m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b =>
    guard m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b &&
    Unrolled.packGroups (parts data) fun gs => FaceSparse.Sliced.cache3 (profileRow v) fun ls =>
      scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b ls fastN8X0Y0Z0 gs

theorem fast_ok {data v bound} (h : fast data v bound=true) : FaceRoot.Rapid.fast data v bound=true := by
  simp only [fast,forced_eq] at h
  obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp h
  rw [scalar_eq _ valid] at ok
  exact ok

def angle (s : Seed) (f : Fin 36) (F : Face) :=
  FaceEnum.all (fun a : Axis => CAP.frcN (third s f a) fun t => F.mu a == weight s (500+t)) &&
    FaceEnum.all (fun k : Fin 12 => CAP.frcN (edgeId s f (k.val/4)) fun e => CAP.frcN (k.val%4) fun r =>
      Pair.forceInt (weight s (736+4*e+r)) fun w => 0 ≤ w && w ≤ 2^26 && F.lam k == w)
theorem angle_eq (s : Seed) (f : Fin 36) (F : Face) : angle s f F=angleCap s f F := rfl

def face (p : BatchPage) (i : Nat) (s : Seed) (lines : Nat) (f : Fin 36) :=
  CAP.frcN (faceNo i f) fun k =>
  CAP.frcN (start p.data k) fun a => CAP.frcN (start p.data (k+1)) fun b =>
  CAP.frcN (bytes p.data.masks a (b-a)) fun gs => CAP.frcN (profile p.data i f) fun v =>
  Pair.forceInt (fee p.data i f) fun bound =>
    let F := inputFace v bound
    (0<bytes gs 0 1 && bytes gs 0 1<31 && b==a+1+76*bytes gs 0 1 && fast gs v bound) &&
    (angle s f F && FaceEnum.all (lineMatch s lines f v)) && fastCoverage (parts gs) (FaceRate.record p.shape k)
def leaf (p : FaceHybrid.Data) (i : Nat) :=
  let s := FaceSparse.seed p.sparse i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun mesh => CAP.frcN (FaceSparse.leafLines p.sparse i) fun lines =>
    FaceEnum.all (face p.root i {s with root:=u,topology:=mesh} lines)

theorem face_ok {p i s lines f} (ok : face p i s lines f=true) : FaceRoot.Rapid.face p i s lines f=true := by
  simp only [face,FaceRoot.Rapid.face,frcE,Pair.forceInt_eq,Bool.and_eq_true_iff,angle_eq] at ok ⊢
  exact ⟨⟨⟨ok.1.1.1,Bool.or_eq_true_iff.mpr (Or.inl (fast_ok ok.1.1.2))⟩,ok.1.2⟩,ok.2⟩

/-- Same statement as `Rapid.accepted`; the previous check stays as fallback. -/
theorem accepted (p : FaceHybrid.Data) (i : Nat)
    (same : atSeed p.root.graph p.root.data i=FaceSparse.seed p.sparse i)
    (lines : FaceBanks.perLeaf p.sparse i 0=true) (ok : (leaf p i || FaceRoot.Rapid.leaf p i)=true) :
    ∀ f,verify p.root i f=true := by
  apply FaceRoot.Rapid.accepted p i same lines
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · simp only [leaf,FaceRoot.Rapid.leaf,frcE,FaceEnum.all_spec] at h ⊢
    exact fun f => face_ok (h f)
  · exact h
#print axioms accepted
end
end T20.Quick.Root
