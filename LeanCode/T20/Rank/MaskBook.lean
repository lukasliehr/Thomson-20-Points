import T20.Rank.MaskPaths
import T20.Rank.MaskTop
import T20.Rank.MaskPayLow
import T20.Rank.PanelShelf
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile FaceWide

structure ShelfEntry where
  pos : Position
  permit : Permit
  wide : Kernel.Table
  flags : Valid pos permit
  source : Backed high pos wide

def combineTable (u : Payload) : Kernel.Table := fun k =>
  Algebra.join (fun c => centered (u c k))

def buildEntry {p : Position} {u : Permit} {a : Payload} (flag : Valid p u)
    (h : Columns a (original shelf p)) : ShelfEntry where
  pos := p
  permit := u
  wide := combineTable a
  flags := flag
  source := ⟨a,h,fun _ => rfl⟩

structure IndexBook where
  records : Array ShelfEntry
  directory : Nat

def candidates (book : IndexBook) (p : Position) :=
  book.records[Routing.bytes book.directory (2*(key 4 p - 585)) 2]?

def pointerOK (r : R) (f : Fin 36) (t : Tape) (w : Pointer) (e : ShelfEntry) :=
  e.pos.x == w.pos.x && e.pos.y == w.pos.y && e.pos.z == w.pos.z &&
    topChecks r f t w.start w.pos e.permit e.wide

def lastCheck (book : IndexBook) (r : R) (f : Fin 36) (t : Tape) (w : Pointer) :=
  if w.stage.val<4 then true else
    match candidates book w.pos with
    | none => false
    | some e => pointerOK r f t w e

theorem top_price {book r f t w} (ok : lastCheck book r f t w = true) (hd : ¬w.stage.val<4) :
    Paid low r f t w.stage w.pos w.start := by
  have e : w.stage=4 := Fin.ext (by change w.stage.val=4;omega)
  rw [e]
  rw [lastCheck,if_neg hd] at ok
  split at ok
  · contradiction
  · rename_i item _
    simp only [pointerOK,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨h,k⟩,l⟩,doneCheck⟩ := ok
    have aligned : item.pos = w.pos := (show ∀ x y : Position,
        x.x=y.x → x.y=y.y → x.z=y.z → x=y by
      rintro ⟨a,b,c⟩ ⟨d,g,i⟩ rfl rfl rfl
      rfl) _ _ h k l
    rw [←aligned] at doneCheck ⊢
    exact approved_top item.source item.flags doneCheck

def lastRow (book : IndexBook) (r : R) (f : Fin 36) (t : Tape) :=
  CAP.Enum.allBelow (fun j => lastCheck book r f t (t.pointer j)) t.size

def lastSheet (book : IndexBook) (r : R) (s : Fin 36 → Tape) := ∀ f,lastRow book r f (s f)=true

theorem completed {book r page} (routes : Traversed r page)
    (small : smallSheet r page) (big : lastSheet book r page) (f : Fin 36) :
    Checked low r f (page f) := by
  apply routes.to_checked
  intro j h
  by_cases p : ((page f).pointer j).stage.val < 4
  · exact small_sound (small f) h p
  · exact top_price ((CAP.Enum.allBelow_iff _ _).mp (big f) j h) p

#print axioms completed
end
end T20.Rank.Traverse
