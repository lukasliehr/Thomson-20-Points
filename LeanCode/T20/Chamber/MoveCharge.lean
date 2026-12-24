import T20.Chamber.MoveReplay
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Controls Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

open FaceTile FaceWide
open T20.Rank.Bulk (here slot slot_index)
open T20.Rank.Traverse (Tape Pointer low table table_ok LowPos Backed contained contained_bit masks_mem)

def lineTests : Prop :=
  ∀ (r : R) (f : Fin 36) (v : Level) (i : Index), binSet r f i → ∀ a : A,
    checkLine (knotOf v.castSucc i a) (coefficients r f a)
      (T20.Rank.Bulk.endpoints v.castSucc (lines r f v) i a) = true

def away (v : Level) (p : Position) :=
  ((2^512-1) ^^^ FacePlan.positiveBits v.val p) ||| reject v.val p

def paid (r : R) (f : Fin 36) (t : Tape) (a : ℕ) (v : Level) (p : Position) :=
  decide (LowPos v.val p) &&
    (t.inactive a == 0 || contained (t.inactive a) (away v p)) &&
    (t.length a == 0 || replay r f v p (table v p) (t.groups a))

def atPoint (r : R) (f : Fin 36) (t : Tape) (w : Pointer) :=
  if h : w.stage.val<4 then paid r f t w.start ⟨w.stage.val,h⟩ w.pos else false

def checked (r : R) (f : Fin 36) (t : Tape) :=
  pass r f (t.lookup 3) && CAP.Enum.allBelow (fun j => atPoint r f t (t.pointer j)) t.size

def paidAll (r : R) (D : Fin 36 → Tape) := ∀ f,checked r f (D f) = true

theorem honest {r f t a v} {Y : Config} {i : Index}
    (hy : Trial r Y) (bin : binSet r f i) (loc : location r Y f i)
    (line : lineTests) (hit : (Tape.mark t a).testBit (slot (Fin.castSucc v) i).val=true)
    (h : paid r f t a v (here v.castSucc i)=true) :
    Good r f (knotOf v.castSucc i)
      (asCell (stored r f v (here v.castSucc i)) (low v) (here v.castSucc i) (slot v.castSucc i)) := by
  simp only [paid,Bool.and_eq_true,Bool.or_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨bound,dead⟩,cost⟩ := h
  intro live
  have erased : (away v (here v.castSucc i)).testBit (slot v.castSucc i).val = false := by
    have live' : 0 ≤ readE (low v) (here v.castSucc i) (slot v.castSucc i) 0 := live
    rw [away,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      FacePlan.source_live (T20.Rank.Traverse.positive v _ bound),
      decide_eq_true live',decide_eq_true (slot v.castSucc i).isLt,clear hy loc v]
    rfl
  rw [Tape.mark,Nat.testBit_or,Bool.or_eq_true_iff] at hit
  obtain ⟨g,mem,select⟩ := masks_mem (hit.resolve_left (by
    intro incl
    have nz := dead.resolve_left (by intro e; simp [e] at incl)
    have eq := contained_bit nz incl
    rw [erased] at eq
    contradiction))
  have r0 := cost.resolve_left (by intro z; simp [Tape.groups,z] at mem)
  obtain ⟨u,cols,worked⟩ := of_replay (table_ok (l:=v) bound) r0
  refine ⟨?_,T20.Rank.Bulk.group_pays cols worked mem _ select⟩
  intro x
  have b := line r f v i bin x
  rw [←endpoint_value r f v.castSucc (lines r f v) i] at b
  exact b

#print axioms honest
end
end T20.Chamber.Move.Local
