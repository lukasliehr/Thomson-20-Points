import T20.FaceSparse
import T20.FaceEnum
import T20.FaceWordBinding
open Finset
namespace T20.FaceSparse
open FaceTile FacePlan Routing
noncomputable section
structure Panel where
  d : Nat
  x : Nat
  payload : Nat → Payload
def width (v : Panel) := 1 <<< v.d
def pos (v : Panel) (k : Nat) : Position := ⟨v.x,k/width v,k%width v⟩
def depth (s : Seed) := FacePlan.depthFor s.grid
def capRun (p : Panel) (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (r dir : Nat) (atY : Nat) :=
  let t := pos p atY
  CAP.frcN (tileOffset dir p.d t) fun off =>
    if off=0 then true else
    CAP.frcN (nGroups r off) fun count =>
    if count=0 then true else
    let tail := tag r off (count-1)
    if tail<2 then !(List.range count).any (fun j => decide (2≤tag r off j)) else
      let groups := localRates r off
      FaceRoot.packGroups groups (fun gs => FaceEnum.packedRun (physicalFace s lines bound f (8 <<< p.d) t) (decode (p.payload atY) stripes) gs)
private theorem frcE {α} (n : Nat) (k : Nat → α) : CAP.frcN n k=k n := rfl
private theorem emptyRates {r off : Nat} (none : ¬∃ j<nGroups r off,2≤tag r off j) : localRates r off=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr; intro g hg
  obtain ⟨j,jin,eq⟩ := List.mem_filterMap.mp hg
  have low := not_le.mp (fun v => none ⟨j,List.mem_range.mp jin,v⟩)
  simp only [if_pos low] at eq
  contradiction
theorem capRun_sound {p s lines bound f r dir k} (ok : capRun p s lines bound f r dir k = true) :
    oneTile s lines bound f p.d r dir (pos p k) (p.payload k)=true := by
  simp only [capRun,frcE] at ok
  simp only [oneTile,frcE,Bool.or_eq_true_iff,beq_iff_eq,List.isEmpty_iff]
  split at ok
  · exact Or.inl ‹_›
  · right; split at ok
    · left;apply emptyRates;omega
    · split at ok
      · left; apply emptyRates
        intro ⟨j,hj,h⟩
        have q : (List.range (nGroups r (tileOffset dir p.d (pos p k)))).any (fun j => decide (2≤tag r (tileOffset dir p.d (pos p k)) j))=true := List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,decide_eq_true h⟩
        rw [q] at ok; contradiction
      · exact Or.inr ok

def allTiles (p : Panel) (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (r dir : Nat) :=
  let n := width p
  if depth s < p.d then true else
    let first := tileId p.d (pos p 0)
    let segment := bytes dir (2*first) (2*n*n)
    if segment=0 then true else CAP.Enum.allBelow (capRun p s lines bound f r dir) (n*n)

private theorem tileAdd (p : Panel) (j : Nat) : tileId p.d (pos p j)=tileId p.d (pos p 0)+j := by
  unfold tileId pos width
  simp only [Nat.zero_div,Nat.zero_mod,Nat.add_zero,Nat.add_mul,Nat.add_assoc]
  rw [Nat.mul_comm (j / (1 <<< p.d)) (1 <<< p.d),Nat.div_add_mod]

private theorem subBytes (v off len start count : Nat) (fit : start+count≤len) :
    bytes (bytes v off len) start count=bytes v (off+start) count := by
  change FaceWordBinding.readBits (FaceWordBinding.readBits v (8*off) (8*len)) (8*start) (8*count)=_
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega),←Nat.mul_add];rfl

theorem allTiles_sound {p s lines bound f r dir} (ok : allTiles p s lines bound f r dir=true)
    (hl : p.d≤depth s) (j : Nat) (hj : j<width p*width p) :
    oneTile s lines bound f p.d r dir (pos p j) (p.payload j)=true := by
  simp only [allTiles,if_neg (not_lt.mpr hl)] at ok
  split at ok
  · rename_i blank
    have sh := congrArg (fun v => bytes v (2*j) 2) blank
    have limit : 2*j+2 ≤ 2*width p*width p := by rw [Nat.mul_assoc];omega
    rw [subBytes _ _ _ _ _ limit] at sh
    have t : bytes 0 (2*j) 2=0 := by simp [bytes]
    rw [t] at sh
    have zero : tileOffset dir p.d (pos p j)=0 := by rw [tileOffset,tileAdd p j,Nat.mul_add]; exact sh
    simp only [oneTile,frcE,zero,beq_self_eq_true,Bool.true_or]
  · exact capRun_sound ((CAP.Enum.allBelow_iff _ _).mp ok j hj)

def checkedFace (item : Page) (p : Panel) (i : Nat) (f : Fin 36) :=
  let s := seed item i
  CAP.frcN s.root fun w => CAP.frcN s.topology fun top => CAP.frcN (leafLines item i) fun ls =>
    CAP.frcN (faceRecord item.plan i f) fun r => CAP.frcN (directory item.plan i f) fun dir =>
    Pair.forceInt (fee item i f) fun target =>
    allTiles p {s with root:=w,topology:=top} ls target f r dir

def pageCheck (item : Page) (panel : Panel) (i : Nat) :=
  let s := seed item i
  CAP.frcN s.root fun w => CAP.frcN s.topology fun top => CAP.frcN (leafLines item i) fun ls =>
  FaceEnum.all (fun f : Fin 36 =>
    CAP.frcN (faceRecord item.plan i f) fun r => CAP.frcN (directory item.plan i f) fun dir =>
    Pair.forceInt (fee item i f) fun target => allTiles panel {s with root:=w,topology:=top} ls target f r dir)

theorem pageCheck_iff (page : Page) (p : Panel) (i : Nat) :
    pageCheck page p i = true ↔ ∀ f, checkedFace page p i f = true := by
  simp only [pageCheck,checkedFace,frcE,Pair.forceInt_eq,FaceEnum.all_spec]
#print axioms pageCheck_iff
end
end T20.FaceSparse
