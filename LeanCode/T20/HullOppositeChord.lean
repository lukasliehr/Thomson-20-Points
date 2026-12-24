import T20.GeometryStrongSides
import T20.HullEdgeIncidence
namespace T20.CaseGeometry
open GeometryStrongReduction
open scoped RealInnerProductSpace
noncomputable section

private theorem affine_cross {a b c d : V}
    (opp : sideMap a b c * sideMap a b d < 0) :
    ∃ t∈Set.Icc (-1:ℝ) 1,∃ x y : ℝ, mix c d t=x • a+y • b := by
  let f := sideMap a b
  have opposite : f c*f d < 0 := opp
  have den : f c-f d≠0 := by
    intro eq
    have := sub_eq_zero.mp eq
    rw [this] at opposite
    exact (mul_self_nonneg _).not_gt opposite
  let t := -(f c+f d)/(f c-f d)
  have hm : t∈Set.Icc (-1:ℝ) 1 := by
    have e : t^2 ≤ 1 := by
      unfold t
      rw [div_pow,div_le_one (sq_pos_of_ne_zero den)]
      nlinarith only [opposite]
    constructor <;> nlinarith only [e,sq_nonneg (t+1),sq_nonneg (t-1)]
  have zero : f (mix c d t)=0 := by
    simp only [mix,map_add,map_smul,smul_eq_mul,t]
    field_simp [den]
    <;> ring
  have e := basis_expand a b c (mix c d t) (mul_ne_zero_iff.mp opp.ne).1
  change sideMap a b (mix c d t)=0 at zero
  rw [zero,zero_div,zero_smul,add_zero] at e
  exact ⟨t,hm,_,_,e⟩

private theorem coeff_nonnegative {a b z : V} {x y : ℝ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (p : 0≤⟪a,b⟫) (q : ⟪a,b⟫<0.425)
    (lo : 0.425 ≤ ⟪a,z⟫) (hi : ⟪b,z⟫≤1) (eq : z=x • a+y • b) : 0<x := by
  have e := congrArg (fun t : V => ⟪a,t⟫) eq
  have g := congrArg (fun t : V => ⟪b,t⟫) eq
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,hb,one_pow,mul_one,real_inner_comm a b] at e g
  have r := mul_le_mul_of_nonneg_right hi p
  have diff : 0<⟪a,z⟫-⟪a,b⟫*⟪b,z⟫ := by linarith only [q,lo,r]
  rw [e,g] at diff
  have pos : 0<1-⟪a,b⟫^2 := by nlinarith [mul_nonneg p (sub_nonneg.mpr q.le)]
  apply pos_of_mul_pos_right _ pos.le
  linarith only [diff]

theorem opposite_chord {a b c d n : V} {s : ℝ}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (opp : sideMap a b c * sideMap a b d < 0)
    (positive : 0≤⟪a,b⟫) (weak : ⟪a,b⟫<0.425)
    (ac : 0.425 ≤ ⟪a,c⟫) (ad : 0.425 ≤ ⟪a,d⟫)
    (bc : 0.425 ≤ ⟪b,c⟫) (bd : 0.425 ≤ ⟪b,d⟫)
    (hs : 0<s) (na : ⟪n,a⟫=s) (nb : ⟪n,b⟫=s) (nc : ⟪n,c⟫=s) (nd : ⟪n,d⟫≤s) :
    ∃ (k t C : ℝ),1≤k ∧ t∈Set.Icc (-1:ℝ) 1 ∧ C∈Set.Icc (-1:ℝ) 1 ∧ mix a b C=k • mix c d t := by
  obtain ⟨t,ht,x,y,eq⟩ := affine_cross opp
  have mt : 0≤(1+t)/2 := by linarith [ht.1]
  have pt : 0≤(1-t)/2 := by linarith [ht.2]
  have avg (z : V) (hz : ‖z‖=1) (lc : 0.425≤⟪z,c⟫) (ld : 0.425≤⟪z,d⟫) :
      0.425≤⟪z,mix c d t⟫ ∧ ⟪z,mix c d t⟫≤1 := by
    have h₁ : ⟪z,c⟫≤1 := by simpa [hc,hz] using real_inner_le_norm z c
    have h₂ : ⟪z,d⟫≤1 := by simpa [hd,hz] using real_inner_le_norm z d
    rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left lc mt,mul_le_mul_of_nonneg_left ld pt]
    · linarith only [mul_le_mul_of_nonneg_left h₁ mt,mul_le_mul_of_nonneg_left h₂ pt]
  obtain ⟨al,ar⟩ := avg a ha ac ad
  obtain ⟨bl,br⟩ := avg b hb bc bd
  have xp := coeff_nonnegative ha hb positive weak al br eq
  have yp := coeff_nonnegative hb ha ((real_inner_comm a b).symm ▸ positive) ((real_inner_comm a b).symm ▸ weak)
    bl ar (eq.trans (add_comm ..))
  have tot := add_pos xp yp
  have lim : x+y ≤ 1 := by
    have e := congrArg (fun z : V => ⟪n,z⟫) eq
    simp only [mix,inner_add_right,real_inner_smul_right,na,nb,nc] at e
    apply le_of_mul_le_mul_right _ hs
    linarith only [e,mul_le_mul_of_nonneg_left nd pt]
  refine ⟨(x+y)⁻¹,t,(x-y)/(x+y),(one_le_inv₀ tot).mpr lim,ht,?_,?_⟩
  · exact ⟨(le_div_iff₀ tot).mpr (by linarith),(div_le_one tot).mpr (by linarith)⟩
  · rw [eq,mix,smul_add,smul_smul,smul_smul]
    congr 2 <;> field_simp <;> ring
#print axioms opposite_chord
end
end T20.CaseGeometry
