import T20.Rank.TopGrid
namespace T20.Rank.Tile
open FaceBinning RankAngles
noncomputable section
abbrev Lines := A → Bool → ℤ

def checkLine (x : Knot) (g : Fin 11 → ℤ) (L : Bool → ℤ) :=
  decide (∀ j : Fin 7, ((6-(j.val:ℤ))*L false+j.val*L true)*262144 ≤ 6*lineNumerator x j g)

def accepted (r : R) (f : Fin 36) (s : A → Knot) (d : FaceCell.Data) : Bool :=
  decide (d.supportErr < 0) ||
    (FaceEnum.all (fun a => checkLine (s a) (coefficients r f a) (d.line a)) &&
      FaceCell.check d (marginWord r f))

theorem accepted_sound {r : R} {f : Fin 36} {s : A → Knot} {d : FaceCell.Data}
    (h : accepted r f s d=true) (link : Aligned r f d) (model : Estimates s d) :
    Receipt r f s d := by
  have active (p : 0 ≤ d.supportErr) :
      FaceEnum.all (fun a => checkLine (s a) (coefficients r f a) (d.line a)) = true ∧
      FaceCell.check d (marginWord r f) = true := by
    simpa only [accepted,decide_eq_false p.not_gt,Bool.false_or,Bool.and_eq_true] using h
  refine ⟨link,model,?_,fun p => (active p).2⟩
  intro p a
  unfold Controls
  exact of_decide_eq_true ((FaceEnum.all_spec _).mp (active p).1 a)

def smaller (S : FaceRoute.Layers) (r : R) (f : Fin 36) (i : Index) (v : Level) (L : Lines) :=
  accepted r f (knotOf v.castSucc i) (words r f (S.data v) (indices v.castSucc i) L)

def finest (D : Tables) (r : R) (f : Fin 36) (i : Index) (L : Lines) :=
  Reached (i 0) (i 1) (i 2) ∧
  (0 ≤ errors i 0 → ∀ k : K, entry r f k ≠ 0 → D.Selected i k) ∧
  accepted r f (knotOf 4 i) (fineData D r f i L)=true

/-- The only variable data at a leaf are the six integer endpoints.
The marked high-resolution fields and their coverage are checked separately. -/
def PricedCell (S : FaceRoute.Layers) (D : Tables) (r : R) (f : Fin 36) (i : Index) :=
  (∃ (v : Level) (L : Lines), smaller S r f i v L=true) ∨
  ∃ L : Lines, finest D r f i L

def Coverage (S : FaceRoute.Layers) (D : Tables) :=
  ∀ r : R, ∀ f : Fin 36, ∀ i : Index, binSet r f i → PricedCell S D r f i

theorem of_coverage {S : FaceRoute.Layers} {D : Tables} (checks : D.Valid)
    (angular : AngularChecks) (cover : Coverage S D) : Complete := by
  intro r f i ok
  rcases cover r f i ok with ⟨v,L,p⟩ | ⟨L,used,need,p⟩
  · exact ⟨v.castSucc,_,accepted_sound p (matched ..) (coarse ok v _ (S.model v) L)⟩
  · exact ⟨4,_,accepted_sound p ⟨fun _ => rfl,fun _ => rfl⟩
      (top_estimates checks angular ok L used need)⟩

theorem ranked {S : FaceRoute.Layers} {D : Tables} (checks : D.Valid)
    (angular : AngularChecks) (cover : Coverage S D) : LocalPrices :=
  local_prices (of_coverage checks angular cover)

#print axioms ranked
end
end T20.Rank.Tile
