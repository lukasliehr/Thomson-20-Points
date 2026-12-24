import T20.CandidateActions
import T20.PolePair
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp

namespace T20
noncomputable section
open scoped RealInnerProductSpace

/-- The images of the north pole and two upper B-triangle vertices determine the map. -/
theorem landmark_ext (p : Fin 3 → ℝ) (h : CandidateBox p) (R S : V ≃ₗᵢ[ℝ] V)
    (h4 : R (conf p 4) = S (conf p 4)) (h9 : R (conf p 9) = S (conf p 9))
    (h11 : R (conf p 11) = S (conf p 11)) : R = S := by
  let r := Real.sqrt (1-(p 1)^2)
  have hb := h.2.1
  change _ ≤ _ ∧ _ ≤ _ at hb
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [mul_pos (show 0 < 1-p 1 by linarith [hb.2]) (show 0 < 1+p 1 by linarith [hb.1])])).ne'
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  have p4 : conf p 4 = (!₂[0,0,1] : V) := rfl
  have p9 : conf p 9 = (!₂[r,0,p 1] : V) := by
    change turn 0 r 0 (p 1) = _
    simp [turn]
  have p11 : conf p 11 = (!₂[-r/2,Real.sqrt 3*r/2,p 1] : V) := by
    change turn 1 r 0 (p 1) = _
    ext k
    fin_cases k
    · change (-1/2:ℝ)*r-(Real.sqrt 3/2)*0 = -r/2
      ring
    · change (Real.sqrt 3/2)*r+(-1/2:ℝ)*0 = Real.sqrt 3*r/2
      ring
    · rfl
  apply DFunLike.ext
  intro v
  let b := 2*v 1/(Real.sqrt 3*r)
  let a := (v 0+b*r/2)/r
  let c := v 2-(a+b)*p 1
  have decomp : v = c • conf p 4 + a • conf p 9 + b • conf p 11 := by
    rw [p4,p9,p11]
    ext k
    fin_cases k
    · change v 0 = c*0 + a*r + b*(-r/2)
      dsimp only [a]
      field_simp [hr] <;> ring
    · change v 1 = c*0 + a*0 + b*(Real.sqrt 3*r/2)
      dsimp only [b]
      field_simp [hs,hr] <;> ring
    · change v 2 = c*1 + a*(p 1)+b*(p 1)
      dsimp only [c]
      ring
  rw [decomp, map_add, map_add, map_smul, map_smul, map_smul, h4, h9, h11] <;> simp

abbrev LandmarkFrame := Fin 20 × Fin 20 × Fin 20
def frame (k : SymKey) : LandmarkFrame := (Action.perm k 4, Action.perm k 9, Action.perm k 11)
set_option maxRecDepth 20000 in
theorem frame_complete : ∀ a b c : Fin 20, b ≠ c → Numeric.PoleBPair a.val b.val →
    Numeric.PoleBPair a.val c.val → ∃ k, frame k = (a,b,c) := by decide +kernel
theorem frame_inj : Function.Injective frame := by decide +kernel

private theorem north_inner (p : Fin 3 → ℝ) (x : V) : inner ℝ (conf p 4) x = x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  change 0*x 0 + 0*x 1 + 1*x 2 = x 2
  ring

theorem key_injective (p : Fin 3 → ℝ) (hp : Function.Injective (conf p)) : Function.Injective symMap := by
  intro k l he
  have eqv (i : Fin 20) : Action.perm k i = Action.perm l i := hp <|
    (Action.rows p k i).symm.trans ((congrArg (fun R : V ≃ₗᵢ[ℝ] V => R (conf p i)) he).trans (Action.rows p l i))
  exact frame_inj (Prod.ext (eqv 4) (Prod.ext (eqv 9) (eqv 11)))

theorem sym_classified (p : Fin 3 → ℝ) (hb : CandidateBox p)
    (hnear : ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104)
    (R : V ≃ₗᵢ[ℝ] V) (hR : Set.range (R ∘ conf p) = Set.range (conf p)) : ∃ k, R = symMap k := by
  classical
  have hp := conf_injective p hb
  have hh (i : Fin 20) : ∃ a, R (conf p i) = conf p a := by
    have hm : R (conf p i) ∈ Set.range (conf p) := by rw [← hR]; exact ⟨i,rfl⟩
    obtain ⟨a,ha⟩ := hm
    exact ⟨a,ha.symm⟩
  choose σ hσ using hh
  have hs : Function.Injective σ := by
    intro i j e
    exact hp (R.injective ((hσ i).trans ((congrArg (conf p) e).trans (hσ j).symm)))
  have sel (i : Fin 20) (hi : (4:Fin 20) ≠ i) (hz : conf p i 2 = p 1) : Numeric.PoleBPair (σ 4).val (σ i).val := by
    apply Numeric.poleProduct p hnear _ _ (hs.ne hi)
    rw [← hσ 4, ← hσ i, R.inner_map_map, north_inner, hz]
  obtain ⟨k,hk⟩ := frame_complete (σ 4) (σ 9) (σ 11) (hs.ne (by decide : (9:Fin 20) ≠ 11))
    (sel 9 (by decide) rfl) (sel 11 (by decide) rfl)
  have h4 := congrArg Prod.fst hk
  have h9 := congrArg (fun f : LandmarkFrame => f.2.1) hk
  have h11 := congrArg (fun f : LandmarkFrame => f.2.2) hk
  apply Exists.intro k
  apply landmark_ext p hb
  · exact (hσ 4).trans ((congrArg (conf p) h4).symm.trans (Action.rows p k 4).symm)
  · exact (hσ 9).trans ((congrArg (conf p) h9).symm.trans (Action.rows p k 9).symm)
  · exact (hσ 11).trans ((congrArg (conf p) h11).symm.trans (Action.rows p k 11).symm)

theorem candidate_symmetry (p : Fin 3 → ℝ) (hb : CandidateBox p)
    (hnear : ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104) :
    let X := conf p
    let sym := fun R : V ≃ₗᵢ[ℝ] V => Set.range (R ∘ X) = Set.range X
    Nat.card {R // sym R} = 12 ∧ (∀ R : V ≃ₗᵢ[ℝ] V, sym R ↔
      ∃ (j : Fin 3) (s t : ℝ), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ∀ v : V, R v = turn j (v 0) (s*v 1) (t*v 2)) := by
  classical
  let P := fun R : V ≃ₗᵢ[ℝ] V => Set.range (R ∘ conf p) = Set.range (conf p)
  let φ : SymKey → {R // P R} := fun k => ⟨symMap k, Action.preserve p k⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => key_injective p (conf_injective p hb) (congrArg Subtype.val h), ?_⟩
    intro R
    obtain ⟨k,hk⟩ := sym_classified p hb hnear R.val R.property
    exact ⟨k,Subtype.ext hk.symm⟩
  have signs (b : Bool) : symSign b = 1 ∨ symSign b = -1 := by cases b <;> simp [symSign]
  constructor
  · change Nat.card {R // P R} = 12
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card]
    decide
  · intro R
    constructor
    · intro hR
      obtain ⟨k,rfl⟩ := sym_classified p hb hnear R hR
      exact ⟨k.1, _, _, signs _, signs _, symMap_apply k⟩
    · rintro ⟨j,s,t,hs,ht,hR⟩
      rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
      all_goals first
        | exact (show R = symMap (j,false,false) from DFunLike.ext _ _ hR) ▸ Action.preserve p _
        | exact (show R = symMap (j,false,true) from DFunLike.ext _ _ hR) ▸ Action.preserve p _
        | exact (show R = symMap (j,true,false) from DFunLike.ext _ _ hR) ▸ Action.preserve p _
        | exact (show R = symMap (j,true,true) from DFunLike.ext _ _ hR) ▸ Action.preserve p _
#print axioms candidate_symmetry
end
end T20
