import T20.FaceWideRoot
import T20.FaceBankSliced
import T20.FaceHybrid
namespace T20.FaceRoot.SharedLines
open FaceTile Routing Finset
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
private theorem controls_same (B : FaceControl.Bank) (z : FaceControl.Col → ℤ) (F L : Nat → Bool → ℤ)
    (same : ∀ q,q<B.bins → ∀ b,F q b=L q b) : FaceControl.check B z F=FaceControl.check B z L := by
  have ep (b) : FaceControl.endpoints B.bins F b=FaceControl.endpoints B.bins L b := by
    apply sum_congr rfl;intro q h;rw [same q (mem_range.mp h) b]
  have sm : FaceControl.small B z F=FaceControl.small B z L := by
    apply Bool.eq_iff_iff.mpr
    simp only [FaceControl.small,decide_eq_true_eq]
    constructor <;> rintro ⟨num,entries⟩ <;> refine ⟨num,fun q b => ?_⟩
    · rw [←same q q.isLt b];exact entries q b
    · rw [same q q.isLt b];exact entries q b
  simp only [FaceControl.check,sm,FaceControl.fullWord,FaceControl.lineWord,ep]
def profileRow (v : Nat) (a : Axis) := bytes v (120+128*a.val) 128
private theorem profile_value (v : Nat) (bound : ℤ) (a : Axis) (q : Bin) (b : Bool) :
    FaceBanks.Sliced.field (profileRow v a) q.val b=(inputFace v bound).line a q b := by
  apply congrArg FaceQueue.signed64
  change FaceWordBinding.readBits (FaceWordBinding.readBits v (8*(120+128*a.val)) (8*128)) (8*(8*(2*q.val+b.toNat))) (8*8)=_
  have qb := q.isLt;have inc : b.toNat≤1 := by cases b <;> decide
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega)]
  apply congrArg (fun start => FaceWordBinding.readBits v start (8*8));omega
def lineMatch (s : Seed) (words : Nat) (f : Fin 36) (v : Nat) (a : Axis) :=
  profileRow v a == bytes words (16*FaceBanks.Sliced.arm s f a 8) 128
private theorem same_line (s words f v a bound q b) (h : lineMatch s words f v a=true) :
    (inputFace v bound).line a q b=FaceSparse.endpoint s words f a 8 q.val b := by
  rw [←profile_value]
  have eq : profileRow v a=bytes words (16*FaceBanks.Sliced.arm s f a 8) 128 := beq_iff_eq.mp h
  rw [eq];exact FaceBanks.Sliced.field_eq _ _ _ _ _ _ _ q.isLt
private theorem saved (p : FaceSparse.Page) (i : Nat) (h : FaceBanks.perLeaf p i 0=true) (f : Fin 36) (v : Nat) (bound : ℤ)
    (link : FaceEnum.all (lineMatch (FaceSparse.seed p i) (FaceSparse.leafLines p i) f v)=true) :
    storedAffine (FaceSparse.seed p i) f (inputFace v bound)=true := by
  simp only [FaceBanks.perLeaf,show ((0 : Fin 4).val)=0 from rfl,Nat.not_lt_zero,if_false,frcE,FaceEnum.all_spec,FaceBanks.perFace,freeze_eq] at h
  simp only [storedAffine,FaceEnum.all_spec,freeze_eq,Control.check_spec]
  intro a
  have origin := h f a
  rw [FaceBanks.test_eq] at origin
  let s := FaceSparse.seed p i
  let words := FaceSparse.leafLines p i
  change FaceControl.check FaceControl.bank8 _ (FaceSparse.endpoint s words f a 8)=true at origin
  rw [controls_same _ _ _ (FaceSparse.endpoint s words f a 8) (fun q hq b => by
    have q8 : q<8 := hq
    have eq := same_line s words f v a bound (Fin.ofNat 8 q) b ((FaceEnum.all_spec _).mp link a)
    simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt q8] using eq)]
  exact origin
def face (p : BatchPage) (i : Nat) (s : Seed) (lines : Nat) (f : Fin 36) :=
  CAP.frcN (faceNo i f) fun k =>
  CAP.frcN (start p.data k) fun a => CAP.frcN (start p.data (k+1)) fun b =>
  CAP.frcN (bytes p.data.masks a (b-a)) fun gs => CAP.frcN (profile p.data i f) fun v =>
  Pair.forceInt (fee p.data i f) fun bound =>
    let F := inputFace v bound
    (0<bytes gs 0 1 && bytes gs 0 1<31 && b==a+1+76*bytes gs 0 1 && FaceWide.Root.groups gs F) &&
    (angleCap s f F && FaceEnum.all (lineMatch s lines f v)) && fastCoverage (parts gs) (FaceRate.record p.shape k)
def leaf (p : FaceHybrid.Data) (i : Nat) :=
  let s := FaceSparse.seed p.sparse i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun mesh => CAP.frcN (FaceSparse.leafLines p.sparse i) fun lines =>
    FaceEnum.all (face p.root i {s with root:=u,topology:=mesh} lines)
theorem accepted (p : FaceHybrid.Data) (i : Nat) (same : atSeed p.root.graph p.root.data i=FaceSparse.seed p.sparse i)
    (lines : FaceBanks.perLeaf p.sparse i 0=true) (ok : leaf p i=true) : ∀ f,verify p.root i f=true := by
  apply FaceWide.Root.accepted
  simp only [FaceWide.Root.leaf,leaf,frcE,FaceEnum.all_spec,same] at ok ⊢
  intro f;specialize ok f
  simp only [face,FaceWide.Root.face,frcE,Pair.forceInt_eq,Bool.and_eq_true_iff] at ok ⊢
  exact ⟨⟨ok.1.1,ok.1.2.1,saved _ _ lines _ _ _ ok.1.2.2⟩,ok.2⟩
#print axioms accepted
end
end T20.FaceRoot.SharedLines
