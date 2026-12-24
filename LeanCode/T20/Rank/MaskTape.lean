import T20.Rank.MaskTracking
import T20.Rank.BulkTop
import T20.Rank.BulkLines

namespace T20.Rank.Traverse
open FaceTile Routing Tile Bulk
noncomputable section

structure Tape where
  rows : Nat
  directory : Nat
  offsets : Nat
  size : Nat

def key (d : Nat) (p : Position) :=
  let w := 1 <<< d
  (w*w*w-1)/7 + (p.x*w+p.y)*w+p.z

structure Pointer where
  stage : Scale
  pos : Position
  start : Nat

def Tape.pointer (t : Tape) (j : Nat) : Pointer :=
  let desc := bytes t.offsets (4*j+2) 2
  ⟨Fin.ofNat 5 (desc/4096), ⟨desc/256%16,desc/16%16,desc%16⟩,bytes t.offsets (4*j) 2⟩

def Tape.split (t : Tape) (a : Nat) := bytes t.rows (a+4) 64
def Tape.inactive (t : Tape) (a : Nat) := bytes t.rows (a+68) 64
def Tape.length (t : Tape) (a : Nat) := bytes t.rows (a+2) 2

def Tape.price (t : Tape) (a j : Nat) : Compact :=
  let k := a + 132 + 76*j
  ⟨bytes t.rows k 8,bytes t.rows (k+8) 4,bytes t.rows (k+12) 64⟩

def Tape.groups (t : Tape) (a : Nat) := (List.range (t.length a)).map (t.price a)

def masks : List Compact → ℕ
  | [] => 0
  | g::gs => g.bits ||| masks gs

theorem masks_mem {l : List Compact} {k : ℕ} (ok : (masks l).testBit k = true) :
    ∃ g ∈ l,g.bits.testBit k = true := by
  induction l with
  | nil => simp [masks] at ok
  | cons g gs ih =>
    rw [masks,Nat.testBit_or,Bool.or_eq_true_iff] at ok
    rcases ok with bit|later
    · exact ⟨g,List.mem_cons_self,bit⟩
    · obtain ⟨h,inList,bit⟩ := ih later
      exact ⟨h,List.mem_cons_of_mem _ inList,bit⟩

def Tape.matching (t : Tape) (j d : Nat) (p : Position) : Bool :=
  let v := t.pointer j
  decide (j<t.size ∧ v.stage.val=d ∧ v.pos.x=p.x ∧ v.pos.y=p.y ∧ v.pos.z=p.z)

def Tape.mark (t : Tape) (a : Nat) := t.inactive a ||| masks (t.groups a)

def Tape.lookup (t : Tape) (cap : Nat) : Atlas := fun d p =>
  let j := bytes t.directory (key d p) 1 - 1
  if d ≤ cap ∧ t.matching j d p = true then
    let a := (t.pointer j).start
    ⟨t.mark a,t.split a⟩
  else ⟨0,0⟩

theorem Tape.bound {t : Tape} {cap : Nat} {l : Scale} {p : Position} {i : Lane}
    (h : (t.lookup cap l.val p).ready.testBit i.val = true) :
    l.val ≤ cap ∧ ∃ j < t.size, (t.pointer j).stage = l ∧ (t.pointer j).pos = p ∧
      (t.mark (t.pointer j).start).testBit i.val = true := by
  unfold lookup at h
  dsimp only at h
  split at h
  · rename_i q
    obtain ⟨le,matchOk⟩ := q
    simp only [matching,decide_eq_true_eq] at matchOk
    obtain ⟨lt,eq,hx,hy,hz⟩ := matchOk
    refine ⟨le,_,lt,Fin.ext eq,?_,h⟩
    exact (show ∀ a b : Position, a.x=b.x → a.y=b.y → a.z=b.z → a=b by
      rintro ⟨x,y,z⟩ ⟨u,v,w⟩ rfl rfl rfl
      rfl) _ _ hx hy hz
  · simp at h

#print axioms Tape.bound
end
end T20.Rank.Traverse
