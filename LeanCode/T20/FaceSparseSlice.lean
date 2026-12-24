import T20.FaceSparsePlane
import T20.FaceGuarded
namespace T20.FaceSparse.Sliced
open FaceTile FacePlan Routing
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
def cache3 {α} (a : Axis → Nat) (k : (Axis → Nat) → α) :=
  CAP.frcN (a 0) fun u => CAP.frcN (a 1) fun v => CAP.frcN (a 2) fun w => k ![u,v,w]
private theorem cache3_eq {α} (a : Axis → Nat) (k : (Axis → Nat) → α) : cache3 a k=k a := by
  simp only [cache3,frcE]
  apply congrArg k; funext x; fin_cases x <;> rfl
def rowStart (s : Seed) (f : Fin 36) (a : Axis) (n : Nat) (t : Position) :=
  (2*edgeId s f a+sign s f a)*(2*s.grid-8)+(n-8)+8*origin t a
def limb (v : Nat) (q : Bin) (b : Bool) := FaceQueue.signed64 (bytes v (8*(2*q.val+b.toNat)) 8)
theorem limb_eq (s : Seed) (w : Nat) (f : Fin 36) (a : Axis) (n : Nat) (t : Position) (q : Bin) (b : Bool) :
    limb (bytes w (16*rowStart s f a n t) 128) q b = endpoint s w f a n (8*origin t a+q.val) b := by
  apply congrArg FaceQueue.signed64
  change FaceWordBinding.readBits (FaceWordBinding.readBits w (8*(16*rowStart s f a n t)) (8*128)) (8*(8*(2*q.val+b.toNat))) (8*8)=_
  have qb := q.isLt
  have inc : b.toNat≤1 := by cases b <;> decide
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega)]
  apply congrArg (fun start => FaceWordBinding.readBits w start (8*8))
  unfold rowStart
  omega
def withFace {α} (s : Seed) (w : Nat) (fee : Int) (f : Fin 36) (n : Nat) (t : Position) (k : Face → α) :=
  cache3 (fun a => bytes w (16*rowStart s f a n t) 128) (fun ls =>
    k {physicalFace s w fee f n t with line := fun a q b => limb (ls a) q b})
theorem withFace_eq {α} (s : Seed) (w : Nat) (fee : Int) (f : Fin 36) (n : Nat) (t : Position) (k : Face → α) :
    withFace s w fee f n t k=k (physicalFace s w fee f n t) := by
  simp only [withFace,cache3_eq,limb_eq];rfl
def tile (p : Panel) (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (r dir : Nat) (atY : Nat) :=
  let t := pos p atY
  CAP.frcN (tileOffset dir p.d t) fun off =>
    if off=0 then true else
    CAP.frcN (nGroups r off) fun count =>
    if count=0 then true else
    let tail := tag r off (count-1)
    if tail<2 then !(List.range count).any (fun j => decide (2≤tag r off j)) else
      FaceRoot.packGroups (localRates r off) (fun gs => withFace s lines bound f (8 <<< p.d) t fun F =>
        FaceGuarded.fast F (decode (p.payload atY) stripes) gs)
theorem tile_eq (p s l b f r dir j) : tile p s l b f r dir j=capRun p s l b f r dir j := by
  simp only [tile,capRun,withFace_eq,FaceGuarded.fast_eq,FaceEnum.packed_eq]
def page (p : Page) (panel : Panel) (i : Nat) :=
  let s := seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun top => CAP.frcN (leafLines p i) fun ls =>
  let s' := {s with root:=u,topology:=top}
  FaceEnum.all fun f : Fin 36 =>
    if depth s'<panel.d then true else
    CAP.frcN (directory p.plan i f) fun dir =>
    let n := width panel
    if bytes dir (2*tileId panel.d (pos panel 0)) (2*n*n)=0 then true else
    CAP.frcN (faceRecord p.plan i f) fun r => Pair.forceInt (fee p i f) fun bound =>
    CAP.Enum.allBelow (tile panel s' ls bound f r dir) (n*n)
theorem page_eq (p : Page) (panel : Panel) (i : Nat) : page p panel i=pageCheck p panel i := by
  have f (p s l b f r d) : tile p s l b f r d=capRun p s l b f r d := funext (fun _ => tile_eq ..)
  simp only [page,pageCheck,allTiles,frcE,Pair.forceInt_eq,f]
theorem sound {p panel i} (h : page p panel i=true) : pageCheck p panel i=true := (page_eq p panel i).symm.trans h
#print axioms sound
end
end T20.FaceSparse.Sliced
