import T20.Rank.SelectedDihedral
namespace T20.Rank.Tile
open T20.Dihedral RankAngles
noncomputable section

def entry (r : R) (f : Fin 36) (k : K) := lam r (pick r f (axis k)) (exponent k)
def errors (i : Index) (j : Nat) :=
  FineCells.field 32 (i 1).val (i 2).val j (actualErrors (i 0))
def fineData (D : Tables) (r : R) (f : Fin 36) (i : Index) (L : A → Bool → ℤ) :
    FaceCell.Data where
  line := L
  mu a := matrixWord r (500+(tip r f a).val)
  lam := entry r f
  support := FineCells.supAt (m:=32) nodeRows (i 0) (i 1) (i 2)
  supportErr := errors i 0
  theta p a := FineCells.wordAt (m:=32) nodeRows (i 0) (i 1) (i 2) a p
  pos a := errors i (1+a.val)
  neg a := errors i (4+a.val)
  cosine p k := if entry r f k = 0 then 0 else D.word i p k
  dihed k := if entry r f k = 0 then 2^27 else D.loss i k

theorem top_point (i : Index) (u : A → ℝ) (a : A) :
    point (knotOf 4 i) u a = gridAt 32 (i a) (u a) := by
  have h := knots 4 (i a)
  have ind : subindex 4 (i a)=(i a).val := Nat.div_one _
  rw [point,knotOf,h.2.1,h.2.2.1,ind,show subdivisions 4=32 from rfl]
  unfold gridAt GridSupport.lerp
  ring

theorem top_estimates {D : Tables} (valid : D.Valid) (all : AngularChecks)
    {r : R} {f : Fin 36} {i : Index} (ok : binSet r f i) (L : A → Bool → ℤ)
    (hit : Reached (i 0) (i 1) (i 2))
    (used : 0 ≤ errors i 0 → ∀ k : K, entry r f k ≠ 0 → D.Selected i k) :
    Estimates (knotOf 4 i) (fineData D r f i L) := by
  intro u parts good
  have nw : ¬ FineCells.weak 32 (i 0) (i 1) (i 2) := by
    have a := nonweak ok 4
    have val (t) : indices 4 i t=(i t).val := Nat.div_one _
    rw [val,val,val,show subdivisions 4=32 from rfl] at a
    exact a
  unfold possible at good
  simp only [top_point] at good
  have h := supported_angles all hit nw (parts 0) (parts 1) (parts 2) good
  dsimp only at h ⊢
  simp only [top_point]
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro k
  by_cases z : entry r f k = 0
  · simpa only [fineData,z,if_pos,Int.cast_zero,Int.cast_pow,Int.cast_ofNat,
      FaceCell.mean,mul_zero,Finset.sum_const_zero,zero_add] using
      inactive (i 0) (i 1) (i 2) (parts 0) (parts 1) (parts 2) (axis k) (2*(exponent k).val+1)
  · simp only [fineData,if_neg z]
    exact Tables.estimate valid (used h.1 k z) parts

#print axioms top_estimates
end
end T20.Rank.Tile
