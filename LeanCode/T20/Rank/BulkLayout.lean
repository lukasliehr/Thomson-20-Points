import T20.Rank.BulkComplete
namespace T20.Rank.Bulk
open Finset CaseGeometry Tile FaceBinning RankAngles Shares FaceTile
noncomputable section

abbrev GridLines := A → ℕ → Bool → ℤ

def origin (p : Position) (a : A) := if a=0 then p.x else if a=1 then p.y else p.z

def panel (r : R) (f : Fin 36) (B : GridLines) (t : Position) : Face where
  mu a := matrixWord r (500+(tip r f a).val)
  lam := entry r f
  line a q b := B a (origin t a * 8 + q.val) b
  threshold := target r f

def here (l : Scale) (i : Index) := position (indices l i 0) (indices l i 1) (indices l i 2)
def slot (l : Scale) (i : Index) := number (indices l i 0) (indices l i 1) (indices l i 2)

def endpoints (l : Scale) (B : GridLines) (i : Index) : Lines :=
  fun a => B a (indices l i a)

theorem slot_index (l : Scale) (i : Index) (a : A) :
    cubeIndex (here l i) (slot l i) a = indices l i a := by
  fin_cases a <;> simp [cubeIndex,here,slot,position,number,index,Fin.ofNat] <;> omega

theorem endpoint_value (r : R) (f : Fin 36) (l : Scale) (B : GridLines) (i : Index) :
    (fun a => (panel r f B (here l i)).line a (index (slot l i) a)) = endpoints l B i := by
  funext a
  change B a (cubeIndex (here l i) (slot l i) a) = B a (indices l i a)
  rw [slot_index]

theorem words_as_cell (r : R) (f : Fin 36) (l : Scale) (B : GridLines) (i : Index) (D : Layer) :
    asCell (panel r f B (here l i)) D (here l i) (slot l i) =
    words r f D (indices l i) (endpoints l B i) := by
  rw [←endpoint_value r f l B i]
  rfl

theorem from_panel {r : R} {f : Fin 36} {i : Index} (ok : binSet r f i)
    (v : Level) (D : Layer) (valid : FaceSparse.CellEstimate D v) (B : GridLines)
    (h : Good r f (knotOf v.castSucc i) (asCell (panel r f B (here v.castSucc i))
      D (here v.castSucc i) (slot v.castSucc i))) :
    Charge r f i := by
  rw [words_as_cell] at h
  exact ⟨v.castSucc,_,matched ..,coarse ok v D valid _,h⟩

#print axioms from_panel
end
end T20.Rank.Bulk
