import T20.Rank.BulkDihedral
namespace T20.Rank.Bulk
open FaceTile Tile RankAngles Shares Dihedral128
noncomputable section

def Positive (r : R) (f : Fin 36) := ∀ a,0 ≤ matrixWord r (500+(tip r f a).val)

theorem high_transfer {D : Tables} {r : R} {f : Fin 36} {i : Index} {B : GridLines}
    (links : LinkedTables D) (pos : Positive r f)
    (p : Pays (target r f) (asCell (panel r f B (here 4 i)) high (here 4 i) (slot 4 i))) :
    Pays (target r f) (fineData D r f i (endpoints 4 B i)) := by
  have h := raises (θ:=fun c a => FineCells.wordAt (m:=32) nodeRows (i 0) (i 1) (i 2) a c)
    p (fun c a => fine_angle i c a) pos
  refine h.transfer (endpoint_value r f 4 B i) rfl rfl rfl
    (funext fun a => fine_error i (1+a.val)) (funext fun a => fine_error i (4+a.val))
    (funext (fine_support i)) (fine_error i 0) ?_
  intro k hk
  change entry r f k ≠ 0 at hk
  simp only [fineData,hk,if_false,asCell]
  exact ⟨fun c => fine_cos links i c k,fine_loss links i k⟩

def Ready (D : Tables) (r : R) (f : Fin 36) (i : Index) :=
  Reached (i 0) (i 1) (i 2) ∧
  (0 ≤ errors i 0 → ∀ k, entry r f k ≠ 0 → D.Selected i k)

theorem high_charge {D : Tables} {r : R} {f : Fin 36} {i : Index} {B : GridLines}
    (ok : binSet r f i) (links : LinkedTables D) (valid : D.Valid) (pos : Positive r f)
    (ready : Ready D r f i)
    (h : Good r f (knotOf 4 i) (asCell (panel r f B (here 4 i)) high (here 4 i) (slot 4 i))) :
    Charge r f i := by
  refine ⟨4,_,⟨fun _ => rfl,fun _ => rfl⟩,
    top_estimates valid grid128 ok (endpoints 4 B i) ready.1 ready.2,?_⟩
  intro active
  have live : 0 ≤ readE high (here 4 i) (slot 4 i) 0 := by
    rw [fine_error]
    exact active
  have paid := h live
  refine ⟨?_,high_transfer links pos paid.2⟩
  intro a
  change checkLine _ _ (endpoints 4 B i a) = true
  rw [←endpoint_value r f 4 B i]
  exact paid.1 a

#print axioms high_charge
end
end T20.Rank.Bulk
