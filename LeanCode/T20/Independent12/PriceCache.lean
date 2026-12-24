import T20.Rank.MaskPayLow
import T20.Independent12.Unrolled
namespace T20.Rank.Traverse.PriceCache
open FaceTile FacePlan Bulk Tile FaceBinning FaceWide Routing
noncomputable section
set_option maxHeartbeats 65000
set_option maxRecDepth 80000
set_option Elab.async false

private theorem force {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

theorem cache3_eq {α} (a : Axis → Nat) (k : (Axis → Nat) → α) :
    FaceSparse.Sliced.cache3 a k = k a := by
  simp only [FaceSparse.Sliced.cache3,force]
  apply congrArg k
  funext x;fin_cases x <;> rfl

def lockFace {α} (f : Face) (k : Face → α) :=
  freeze f.mu fun m => freeze f.lam fun l =>
  Pair.forceInt f.threshold fun t => k {f with mu:=m,lam:=l,threshold:=t}

theorem lockFace_eq {α} (f : Face) (k : Face → α) : lockFace f k = k f := by
  simp only [lockFace,freeze_eq,Pair.forceInt_eq]

def lockTape {α} (t : Tape) (k : Tape → α) :=
  CAP.frcN t.rows fun r => CAP.frcN t.offsets fun o => CAP.frcN t.size fun n =>
    k {t with rows:=r,offsets:=o,size:=n}

theorem lockTape_eq {α} (t : Tape) (k : Tape → α) : lockTape t k = k t := rfl

def atPointer {α} (w : Pointer) (k : Pointer → α) :=
  CAP.frcN w.start fun s => CAP.frcN w.stage.val fun d =>
  CAP.frcN w.pos.x fun x => CAP.frcN w.pos.y fun y => CAP.frcN w.pos.z fun z =>
    k ⟨Fin.ofNat 5 d,⟨x,y,z⟩,s⟩

theorem atPointer_eq {α} (w : Pointer) (k : Pointer → α) : atPointer w k = k w := by
  simp only [atPointer,force,show Fin.ofNat 5 w.stage.val = w.stage from Fin.ext (Nat.mod_eq_of_lt w.stage.isLt)]

def cut (W : A → Nat) (l : Scale) (p : Position) (a : A) :=
  let i := Bulk.origin p a * 8
  bytes (Block.row (W a) (Block.pickPart l i)) (16*(i%64)) 128

def price (v : Face) (W : A → Nat) (t : Tape) (w : Pointer) :=
  if h : w.stage.val < 4 then
    let d : Level := ⟨w.stage.val,h⟩
    decide (LowPos d.val w.pos) &&
      (t.inactive w.start == 0 || blank t w.start d.val w.pos) &&
      (t.length w.start == 0 ||
        Unrolled.packGroups (t.groups w.start) fun gs =>
        FaceSparse.Sliced.cache3 (cut W w.stage w.pos) fun lines =>
          Fast.calculate v lines (table d w.pos) gs)
  else true

def template (r : R) (f : Fin 36) := stored r f 0 ⟨0,0,0⟩
theorem sameCharge (r : R) (f : Fin 36) (l : Scale) (p : Position) (lines t gs) :
    Fast.calculate (template r f) lines t gs = Fast.calculate (stored r f l p) lines t gs := by
  simp only [template,stored,panel,Fast.calculate,Fast.small]
  rfl

theorem price_eq (r f t w) : price (template r f) (Bulk.lineWord r f) t w = smallPrice r f t w := by
  simp only [price,smallPrice,replay,Unrolled.packGroups_eq,FaceRoot.packGroups_eq,cache3_eq]
  split
  · rename_i h
    rw [sameCharge r f w.stage w.pos]
    rfl
  · rfl

def row (r : R) (f : Fin 36) (t : Tape) :=
  lockTape t fun v =>
  lockFace (template r f) fun s =>
  FaceSparse.Sliced.cache3 (Bulk.lineWord r f) fun z =>
    CAP.Enum.allBelow (fun j => atPointer (v.pointer j) (price s z v)) v.size

theorem row_eq (r f t) : row r f t = smallRow r f t := by
  simp only [row,lockTape_eq,lockFace_eq,cache3_eq,atPointer_eq,price_eq,smallRow]

def sheet (r : R) (s : Fin 36 → Tape) := FaceEnum.all (fun f => row r f (s f))

theorem verified {r s} (ok : sheet r s = true) : smallSheet r s := by
  simpa only [sheet,FaceEnum.all_spec,row_eq,smallSheet] using ok
#print axioms verified
end
end T20.Rank.Traverse.PriceCache
