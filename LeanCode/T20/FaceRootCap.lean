import T20.FaceEnum
import T20.FaceRootSpread
import T20.FaceRootReplay
namespace T20.FaceRoot
set_option maxRecDepth 60000
open FaceTile Routing
noncomputable section
private theorem frcE {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl
private theorem someIndex {r k : Nat} (h : (needMask r).testBit k=true) : ∃ j : Lane,k=8*j.val := by
  have hh : (FaceRate.units 8 512).testBit k=true := (Bool.and_eq_true_iff.mp (by simpa only [needMask,Nat.testBit_and] using h)).2
  have units : FaceRate.units 8 512=CAP.packSum 8 512 (fun _ => 1) := CAP.ones_eq 8 512 (by decide)
  have bounded : FaceRate.units 8 512 < 2^(8*512) := units ▸ CAP.packSum_lt 8 512 _ (fun _ _ => by decide)
  have lt : k < 8*512 := by
    by_contra! hz
    rw [Nat.testBit_lt_two_pow (bounded.trans_le (Nat.pow_le_pow_right (by decide) hz))] at hh
    contradiction
  let j : Lane := ⟨k/8,by omega⟩
  have one : CAP.slot 8 (FaceRate.units 8 512) j.val=1 := by rw [units];exact CAP.slot_packSum _ _ _ (fun _ _ => by decide) _ j.isLt
  have bit := congrArg (fun v : Nat => v.testBit (k%8)) one
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    show (k%8+8*j.val)=k by dsimp [j];omega, show decide (k%8<8)=true by exact decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,hh] at bit
  have rem := Nat.testBit_one_eq_true_iff_self_eq_zero.mp bit.symm
  exact ⟨j,by dsimp [j];omega⟩

def fastInflate (b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => CAP.frcN (fastInflate b k) fun x => FaceTile.expandStep (Fin.ofNat 9 k) x
theorem expands (b k : Nat) : fastInflate b k=FaceTile.expanded b k := by induction k with
  | zero => rfl
  | succ k ih => simp only [fastInflate,FaceTile.expanded,frcE,ih]

def packGroups {α} : List Compact → (List Group → α) → α
  | [],use => use []
  | c::cs,use => CAP.frcN c.num fun p => CAP.frcN c.den fun d => CAP.frcN (fastInflate c.bits 9) fun s =>
    packGroups cs (fun tail => use (⟨p,d,s⟩::tail))
theorem packGroups_eq {α} (gs : List Compact) (k : List Group → α) : packGroups gs k = k (gs.map compactGroup) := by
  induction gs generalizing k with
  | nil => rfl
  | cons a b ih => simp only [packGroups,frcE,expands,ih,List.map_cons,compactGroup,inflate]
def fastCoverage (gs : List Compact) (r : Nat) := CAP.frcN (needMask r) fun mask =>
  (mask &&& Spread.fast (unionBits gs) 9)==mask

private theorem same_coverage (gs : List Compact) (r : Nat) : fastCoverage gs r=matchesPlan gs r := by
  simp only [fastCoverage,frcE,matchesPlan]
  apply congrArg (fun x : Nat => x == needMask r)
  apply Nat.eq_of_testBit_eq;intro k
  by_cases yes : (needMask r).testBit k=true
  · obtain ⟨j,rfl⟩ := someIndex yes
    rw [Nat.testBit_and,Nat.testBit_and,Spread.bits,scatter_bit]
  · simp only [Nat.testBit_and,Bool.eq_false_iff.mpr yes,Bool.false_and]
def passCap (packedMasks v : Nat) (threshold : Int) := packGroups (parts packedMasks) (fun gs =>
  FaceEnum.packedRun (inputFace v threshold) (decode bankN8X0Y0Z0 stripes) gs)
def angleCap (s : Seed) (f : Fin 36) (F : Face) :=
  FaceEnum.all (fun a => F.mu a == weight s (500+third s f a)) &&
    FaceEnum.all (fun k => Pair.forceInt (weight s (736+4*edgeId s f (k.val/4)+k.val%4)) fun w =>
      0 ≤ w && w ≤ 2^26 && F.lam k == w)
private theorem angle_eq (s : Seed) (f : Fin 36) (F : Face) : angleCap s f F=angleOK s f F := by
  apply Bool.eq_iff_iff.mpr
  simp only [angleCap,FaceEnum.all_spec,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,Pair.forceInt_eq,angleOK,and_assoc]
def affineCap (s : Seed) (f : Fin 36) (F : Face) :=
  FaceEnum.all (fun a => freeze (fun k : Fin 11 => originals s f a k.val) (fun z =>
    FaceControl.check FaceControl.bank8 z (fun q v => F.line a (Fin.ofNat 8 q) v)))
private theorem affine_eq (s : Seed) (f : Fin 36) (F : Face) : affineCap s f F=affineOK s f F := by
  rw [affineCap,affineOK,FaceEnum.all_eq]
def capCheck (p : BatchPage) (i : Nat) (f : Fin 36) := CAP.frcN (faceNo i f) fun k =>
  CAP.frcN (start p.data k) fun lo => CAP.frcN (start p.data (k+1)) fun hi =>
  CAP.frcN (bytes p.data.masks lo (hi-lo)) fun gs => CAP.frcN (profile p.data i f) fun v =>
  Pair.forceInt (fee p.data i f) fun threshold =>
  let s := atSeed p.graph p.data i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top =>
    let prep := {s with root:=u,topology:=top}
    let F := inputFace v threshold
    (0<bytes gs 0 1 && bytes gs 0 1<31 && hi==lo+1+76*bytes gs 0 1 && passCap gs v threshold) &&
      (angleCap prep f F && affineCap prep f F) &&
      fastCoverage (parts gs) (FaceRate.record p.shape k)

theorem capCheck_eq (p : BatchPage) (i : Nat) (f : Fin 36) : capCheck p i f = verify p i f := by
  simp only [capCheck,frcE,Pair.forceInt_eq,passCap,packGroups_eq,FaceEnum.packed_eq,
    angle_eq,affine_eq,same_coverage,verify,check,fieldsCheck,coverage,normGroups_eq,cachedRun_eq,record,faceNo]
def whole (p : BatchPage) (i : Nat) := FaceEnum.all (capCheck p i)
theorem whole_iff (p : BatchPage) (i : Nat) : whole p i=true ↔ ∀ f,verify p i f=true := by
  simp only [whole,FaceEnum.all_spec,capCheck_eq]
#print axioms whole_iff
end
end T20.FaceRoot
