import T20.Rank.MaskBook
import T20.Rank.PanelJoined
import T20.Rank.BulkLinesCover
import T20.FaceGridModel8
import T20.FaceGridModel16
import T20.FaceGridModel32
import T20.FaceGridModel64
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile FaceBinning Shares

theorem models (v : Level) : FaceSparse.CellEstimate (low v) v := by
  fin_cases v
  · exact FaceSparse.model8
  · exact FaceSparse.model16
  · exact FaceSparse.model32
  · exact FaceSparse.model64

theorem linked : LinkedTables physical128 := ⟨allNodes,allCells⟩

def certified (r : R) : Prop := ∃ page, Traversed r page ∧ smallSheet r page ∧
    ∃ book : IndexBook, lastSheet book r page

def records (a b : ℕ) := ∀ r : R, a ≤ r.val → r.val < b → certified r

theorem join {a b c : ℕ} (h : records a b) (k : records b c) : records a c := by
  intro r x y
  by_cases lt : r.val < b
  · exact h r x lt
  · exact k r (le_of_not_gt lt) y

theorem unitProof {r : R} {page : Fin 36 → Tape} {book : IndexBook}
    (a : Traversed r page) (b : smallSheet r page) (c : lastSheet book r page) :
    records r.val (r.val+1) := by
  intro s le lt
  have e : s = r := Fin.ext (by omega)
  subst s
  exact ⟨page,a,b,book,c⟩

theorem all_paid (ch : Covers 0 1169) (checks : records 0 1169) : ∀ r, RecordGoal r := by
  have controlsOK : controls := fun r f l i _ dep a =>
    ch r (Nat.zero_le _) r.isLt f l i dep a
  have each (r : R) : certified r := checks r (Nat.zero_le _) r.isLt
  choose pages claims using each
  apply finish (archives:=pages) controlsOK linked models
  intro r
  obtain ⟨a,b,book,h⟩ := claims r
  exact completed a b h

def noneNeeded : IndexBook := ⟨#[],0⟩

#print axioms linked
#print axioms models
#print axioms all_paid
end
end T20.Rank.Traverse
