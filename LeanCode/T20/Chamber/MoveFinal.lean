import T20.Chamber.MoveCharge
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Controls Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

open T20.Rank.Bulk (here slot)
open T20.Rank.Traverse (Tape low models)

theorem charged {r : R} {Y : Config} (hy : Trial r Y) (line : lineTests)
    (h : Hull (maskFor r) Y) {f : Fin 36} {t : Tape} (check : checked r f t=true)
    {i : Index} (bin : binSet r f i) (loc : location r Y f i) :
    (marginWord r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (Tile.dihedral r Y) f := by
  obtain ⟨visit,entries⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨l,flag⟩ := hit bin visit
  obtain ⟨dep,j,hj,same,pos,permit⟩ := Tape.bound flag
  let v : Level := ⟨l.val,by omega⟩
  have eq : l=v.castSucc := Fin.ext rfl
  rw [eq] at same pos permit
  have hcheck := (CAP.Enum.allBelow_iff _ _).mp entries j hj
  simp only [atPoint,same,pos,dif_pos (show v.castSucc.val < 4 from v.isLt)] at hcheck
  have good := honest hy bin loc line permit hcheck
  unfold stored at good
  rw [words_as_cell] at good
  have interpolated (a : A) :
      ∃ u ∈ Set.Icc (0:ℝ) 1, Tile.prod r Y (Tile.pick r f a)=(knotOf v.castSucc i a).left +
        (((knotOf v.castSucc i a).right:ℝ)-((knotOf v.castSucc i a).left:ℝ))*u :=
    T20.Rank.Tile.interpolation (loc a).1 (loc a).2 v.castSucc
  choose z parts places using interpolated
  exact cell_bound hy.1.1 h (matched ..) (coarse bin v _ (models v) _) parts places good

theorem unit_price {r : R} {D : Fin 36 → Tape} (ch : lineTests) (paid : paidAll r D) :
    Prices r := by
  intro Y hy fit
  obtain ⟨h,domains⟩ := fit
  refine ⟨transfer r Y,Tile.dihedral r Y,
    dihedral_nonnegative r hy.1.1 hy.1.2.1 hy.1.2.2.2,?_⟩
  intro f
  obtain ⟨i,ok,box⟩ := Tile.closed h domains f
  exact charged hy ch h (paid f) ok box

def Records (a b : ℕ) := ∀ r : Id,a ≤ r.val → r.val < b → ∃ s,paidAll r s
theorem join {a b c : ℕ} (l : Records a b) (r : Records b c) : Records a c := by
  intro i lo hi
  rcases lt_or_ge i.val b with lt|ge
  · exact l i lo lt
  · exact r i ge hi
theorem fixed {r : R} {D} (h : paidAll r D) : Records r.val (r.val+1) := by
  intro i lo hi
  have e : i=r := Fin.ext (by omega)
  subst i
  exact ⟨D,h⟩
theorem all_faces (ch : lineTests) (p : Records 0 263) : Complete := by
  intro r
  obtain ⟨s,t⟩ := p r (Nat.zero_le _) r.isLt
  exact unit_price ch t

#print axioms all_faces
end
end T20.Chamber.Move.Local
