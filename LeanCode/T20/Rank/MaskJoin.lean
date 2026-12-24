import T20.Rank.MaskTape
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Bulk Shares FaceBinning

def stage (D : Level → Layer) (l : Scale) : Layer :=
  if h : l.val < 4 then D ⟨l.val,h⟩ else high

def controls : Prop :=
  ∀ (r : R) (f : Fin 36) (l : Scale) (i : Index),
    binSet r f i → l.val ≤ lineDepth r → ∀ a,
      checkLine (knotOf l i a) (coefficients r f a) (endpoints l (rankLines r f l) i a)=true

def stored (r : R) (f : Fin 36) (l : Scale) (p : Position) :=
  panel r f (rankLines r f l) p

structure Paid (D : Level → Layer) (r : R) (f : Fin 36) (t : Tape)
    (l : Scale) (p : Position) (a : ℕ) : Prop where
  excluded : ∀ j : Lane, (t.inactive a).testBit j.val=true →
    readE (stage D l) p j 0 < 0
  approved : t.groups a ≠ [] → ∃ u, Columns u (original (stage D l) p) ∧
    FaceSparse.selectedRun (stored r f l p) u (t.groups a)=true
  flags : l = 4 → ∀ i, p = here 4 i → (t.mark a).testBit (slot 4 i).val=true →
    Ready physical128 r f i

theorem Paid.sound {D r f t l p a} (proof : Paid D r f t l p a) (ch : controls)
    {i : Index} (ok : binSet r f i) (dep : l.val ≤ lineDepth r)
    (loc : p = here l i) (used : (t.mark a).testBit (slot l i).val = true) :
    Good r f (knotOf l i) (asCell (stored r f l p) (stage D l) p (slot l i)) := by
  intro active
  refine ⟨?_,?_⟩
  · intro x
    have h := ch r f l i ok dep x
    rw [←endpoint_value r f l (rankLines r f l) i] at h
    subst p
    exact h
  · rw [Tape.mark,Nat.testBit_or,Bool.or_eq_true_iff] at used
    obtain ⟨g,mem,selected⟩ := masks_mem (used.resolve_left
      (fun e => (proof.excluded _ e).not_ge active))
    obtain ⟨u,cols,doneRun⟩ := proof.approved (List.ne_nil_of_mem mem)
    exact group_pays cols doneRun mem _ selected

structure Checked (D : Level → Layer) (r : R) (f : Fin 36) (t : Tape) : Prop where
  positive : Positive r f
  walked : pass r f (t.lookup (lineDepth r))=true
  arithmetic : ∀ j<t.size, let w := t.pointer j; Paid D r f t w.stage w.pos w.start

theorem Checked.charge {D r f t} (book : Checked D r f t) (ch : controls)
    (links : LinkedTables physical128) (model : ∀ v,FaceSparse.CellEstimate (D v) v)
    {i : Index} (ok : binSet r f i) : Charge r f i := by
  obtain ⟨l,marked⟩ := hit ok book.walked
  obtain ⟨depth,j,hj,e,pos,bit⟩ := Tape.bound marked
  have tested := book.arithmetic j hj
  dsimp only at tested
  rw [e] at tested
  have paid := tested.sound ch ok depth pos bit
  clear e
  by_cases lo : l.val < 4
  · let v : Level := ⟨l.val,lo⟩
    rw [pos,stage,dif_pos lo] at paid
    exact from_panel ok v _ (model v) (rankLines r f l) paid
  · have top : l=4 := Fin.ext (by change l.val=4; omega)
    subst l
    have use := tested.flags rfl i pos bit
    rw [pos] at paid
    exact high_charge ok links physical128_ok book.positive use paid

theorem finish {D : Level → Layer} {archives : R → Fin 36 → Tape}
    (ch : controls) (links : LinkedTables physical128) (model : ∀ v,FaceSparse.CellEstimate (D v) v)
    (files : ∀ r f, Checked D r f (archives r f)) : ∀ r, RecordGoal r :=
  Bulk.goal fun r f _ ok => (files r f).charge ch links model ok

#print axioms finish
end
end T20.Rank.Traverse
