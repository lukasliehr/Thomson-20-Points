import T20.CensusQuick
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
noncomputable section

def rawRow (g i : Nat) := CAP.slot 24 g i &&& 1048575
def belowMask (i : Nat) := (1 <<< i)-1
def layLine (g q i : Nat) := frcN (rawRow g i) fun row =>
  Nat.beq (col24 g i) (PackedCensus.spread row) && !row.testBit i &&
  Nat.beq (row &&& belowMask i) ((q >>> (i*(i-1)/2)) &&& belowMask i)
def quickLayout (g q : Nat) := allBelow (layLine g q) 20
theorem row_bit (g : Nat) (i j : Vertex) : (rawRow g i.val).testBit j.val = laneGraph 24 g i j :=
  slot20_bit (by decide) _ _ _
theorem row_lt (g i : Nat) : rawRow g i < 2^20 := Nat.and_le_right.trans_lt (by decide)

theorem layout_spec {g q : Nat} (h : quickLayout g q=true) : laneGraph 24 g = Census.edge q := by
  have row (i : Vertex) := (allBelow_iff _ _).mp h i.val i.isLt
  have parts (i : Vertex) : (col24 g i.val = PackedCensus.spread (rawRow g i.val) ∧
      (rawRow g i.val).testBit i.val = false) ∧
      (rawRow g i.val &&& belowMask i.val) = ((q >>> (i.val*(i.val-1)/2)) &&& belowMask i.val) := by
    simpa only [layLine,force_apply,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] using row i
  have sym (i j : Vertex) : laneGraph 24 g i j = laneGraph 24 g j i := by
    have e := congrArg (fun w : Nat => w.testBit (24*i.val)) (parts j).1.1
    change (col24 g j.val).testBit (24*i.val) = (CensusAssociation.spread (rawRow g j.val)).testBit (24*i.val) at e
    simpa only [col24_bit,spread_bit _ (row_lt g _) i,row_bit,laneGraph] using e
  have lower (j i : Vertex) (lt : i.val<j.val) : laneGraph 24 g j i = Census.upper q i.val j.val := by
    have e := congrArg (fun w : Nat => w.testBit i.val) (parts j).2
    rw [belowMask,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      decide_eq_true lt,Bool.and_true,Bool.and_true,row_bit,Nat.testBit_shiftRight] at e
    simpa only [Census.upper,Nat.add_comm] using e
  funext i j
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · simpa [Census.edge,Nat.blt_eq,lt] using (sym i j).trans (lower j i lt)
  · subst_vars
    obtain rfl : i=j := Fin.ext eq
    have zz : Nat.blt i.val i.val=false := Bool.eq_false_iff.mpr fun h => (Nat.lt_irrefl _) (Nat.blt_eq.mp h)
    simpa [Census.edge,zz,←row_bit] using (parts i).1.2
  · simpa [Census.edge,Nat.blt_eq,Nat.blt_eq.mpr gt,not_lt_of_ge gt.le] using lower i j gt
end
end T20.PackedCensus
