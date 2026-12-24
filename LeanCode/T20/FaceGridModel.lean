import T20.FaceGridRows
namespace T20.FaceSparse
open FaceTile FineCells FaceBinning
noncomputable section
private theorem readSame (r k : Nat) : Dihedral.Planes.signed r k=Support8.readI32 r k := by
  simp only [Dihedral.Planes.signed,Support8.readI32]; rfl

theorem grids_of_sources (v : Level) [NeZero (4*FaceBinning.sub v)]
    (N : Node (FaceBinning.sub v) → Nat) (E I : C (FaceBinning.sub v) → Nat)
    (rows : Node (FaceBinning.sub v) → Nat → Nat)
    (agree : RowBinding N rows)
    (reg : ∀ x : C (FaceBinning.sub v), AngleCells.regular (box (FaceBinning.sub v) x.val))
    (angs : ∀ x y z : Node (FaceBinning.sub v),GridAngle.actualBounds (FaceBinning.sub v) x y z (rows x y.val))
    (supportNodes : ∀ x y z : Node (FaceBinning.sub v),supportNode (FaceBinning.sub v) x y z (rows x y.val))
    (angles : ∀ x y z : C (FaceBinning.sub v),angular (FaceBinning.sub v) x y z (E x) (I x))
    (supports : ∀ x y z : C (FaceBinning.sub v),supportCell (FaceBinning.sub v) x y z (E x))
    (dn : ∀ x : Node (FaceBinning.sub v), Dihedral.Planes.nodes (FaceBinning.sub v) x (N x)=true)
    (de : ∀ x : C (FaceBinning.sub v), Dihedral.Planes.plane (FaceBinning.sub v) x (E x)=true) :
    CellEstimate (fromPlanes (4*FaceBinning.sub v) N E) v := by
  constructor
  intro x y z s t d hs ht hd nw feasible
  have sup := support_cell rows supportNodes (supports x y z) nw hs ht hd feasible
  have ae := angle_cell rows reg angs (angles x y z) sup.1 hs ht hd
  have nd := cert_rows N E rows agree angs x y z
  have error (k : Nat) :
      tableE (fromPlanes (4*FaceBinning.sub v) N E) x y z k=field (FaceBinning.sub v) y.val z.val k (E x) := decodeErr N E x y z k
  refine ⟨(error 0) ▸ sup.1,?_,?_,?_⟩
  · simpa only [fun i => (nd i).1,error] using sup.2
  · intro a
    change _ ≤ _ ∧ _ ≤ _
    simpa only [coord,box,atPoint,fun i => (nd i).2 a,error,cubeLoss,Bool.false_eq_true,if_false,if_true] using ae a
  · intro a e
    have dihed := Dihedral.grid_bound v N E dn de x y z (show 0 ≤ Dihedral.Planes.signed (E x) ((y.val*(4*FaceBinning.sub v)+z.val)*19) from by
      simpa only [field,signed,Nat.add_zero,readSame] using sup.1) a e hs ht hd
    have nv (i : Corner) := decodeNode N E x y z i (4+4*a.val+e.val)
    have ec := decodeErr N E x y z (7+4*a.val+e.val)
    simp only [nv,ec]
    simpa only [readSame,atPoint,Dihedral.gridAt,Nat.add_assoc] using dihed
#print axioms grids_of_sources
end
end T20.FaceSparse
