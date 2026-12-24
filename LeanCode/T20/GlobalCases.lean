import T20.Localization
import T20.CaseGeometry
import T20.PairExclusion

namespace T20
noncomputable section
open Routing
/-- A position in the fixed original census, including its checked block membership. -/
structure CensusPosition where
  b : Addressed
  member : b ∈ addressed
  i : ℕ
  inside : i < b.block.size

namespace CensusPosition
def mask (r : CensusPosition) := bytes r.b.block.masks (80*r.i) 80
def route (r : CensusPosition) := bytes r.b.block.routes r.i 1
def key (r : CensusPosition) := bytes r.b.block.keys (24*r.i) 24
def isTerminal (r : CensusPosition) (t : Terminal) : Prop :=
  (t.index,t.key) = (r.b.block.first+r.i,r.key)

theorem routed (r : CensusPosition) (h0 : r.route ≠ 0) (h1 : r.route ≠ 1) :
    ∃ t ∈ terminals, r.isTerminal t := by
  have cover := every_assignment r.b r.member r.i r.inside
  obtain ⟨_,_,_,_,_,_,_,cover⟩ := cover
  change bytes r.b.block.routes r.i 1 ≠ 0 at h0
  change bytes r.b.block.routes r.i 1 ≠ 1 at h1
  rw [if_neg h0,if_neg h1] at cover
  obtain ⟨_,_,_,_,hkey⟩ := cover
  cases h : terminals[r.route-2]? with
  | none =>
    change (terminals[r.route-2]?).map _ = some _ at hkey
    simp [h] at hkey
  | some t =>
    change (terminals[r.route-2]?).map _ = some _ at hkey
    rw [h] at hkey
    exact ⟨t,List.mem_of_getElem? h,Option.some.inj hkey⟩
end CensusPosition

def lowEnergy (Y : Config) : Prop := energy Y ≤ (150.881568334 : ℝ)
def labelledClose (Y : Config) : Prop := ∃ σ : Equiv.Perm (Fin 20),
  Local.gramDistance (Y ∘ σ) Numeric.referenceConfig ≤ 0.005658

/-- Outstanding semantic interfaces. The checked pair stream discharges every
route-zero row, so there is no pair-exclusion hypothesis in this structure. -/
structure RemainingGlobal : Prop where
  cover : ∀ Y : Config, admissible Y → stationary Y → lowEnergy Y →
    ∃ (σ : Equiv.Perm (Fin 20)) (r : CensusPosition), CaseGeometry.Hull r.mask (Y ∘ σ)
  face : ∀ (r : CensusPosition), r.route = 1 → ∀ Z : Config, admissible Z → stationary Z →
    CaseGeometry.Hull r.mask Z → lowEnergy Z → False
  reference : ∀ (r : CensusPosition), r.isTerminal terminal0 → ∀ Z : Config, admissible Z → stationary Z →
    CaseGeometry.Hull r.mask Z → lowEnergy Z → labelledClose Z
  otherTerminals : ∀ t ∈ [terminal1,terminal2,terminal3,terminal4,terminal5], ∀ r : CensusPosition,
    r.isTerminal t → ∀ Z : Config, admissible Z → stationary Z → CaseGeometry.Hull r.mask Z → lowEnergy Z → False

private theorem relabel_stationary {Y : Config} (h : stationary Y) (σ : Equiv.Perm (Fin 20)) : stationary (Y ∘ σ) := by
  intro i
  exact (Equiv.sum_comp σ (fun j => forceTerm (Y (σ i)) (Y j))).trans (h (σ i))

theorem localization_of_remaining (facts : RemainingGlobal) : GlobalLocalization := by
  intro Y hy hs he
  obtain ⟨σ,r,geometry⟩ := facts.cover Y hy hs he
  let Z := Y ∘ σ
  have e : Congruent Z Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
  have hz := admissible_congruent e hy
  have station := relabel_stationary hs σ
  have budget : lowEnergy Z := (energy_congruent e).trans_le he
  by_cases pair : r.route=0
  · have paid := Pair.c19_pair_excludes r.b r.member r.i r.inside pair Z hz
      (fun i j hij => by simpa only [Z,CensusPosition.mask,CaseGeometry.product,Harmonic.dot3_inner] using geometry.pairs i j hij)
    exact False.elim (not_lt_of_ge budget (by norm_num [lowEnergy] at paid ⊢; exact paid))
  by_cases face : r.route=1
  · exact False.elim (facts.face r face Z hz station geometry budget)
  obtain ⟨t,member,matchKey⟩ := r.routed pair face
  change t ∈ terminal0 :: [terminal1,terminal2,terminal3,terminal4,terminal5] at member
  rcases List.mem_cons.mp member with head | tail
  · subst t
    obtain ⟨τ,hτ⟩ := facts.reference r matchKey Z hz station geometry budget
    exact ⟨τ.trans σ,hτ⟩
  · exact False.elim (facts.otherTerminals t tail r matchKey Z hz station geometry budget)

theorem showcase_of_remaining (facts : RemainingGlobal) : Conclusion :=
  showcase_of_localization (localization_of_remaining facts)
#print axioms showcase_of_remaining
end
end T20
