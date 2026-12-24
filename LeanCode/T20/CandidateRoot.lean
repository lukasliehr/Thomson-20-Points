import T20.Candidate
import T20.NumericSeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace T20.CandidateRoot
noncomputable section
open Set
open scoped Topology BigOperators
abbrev P := Fin 3 → ℝ
abbrev F (p : P) := energy (conf p)
abbrev ε : ℝ := 1 / (10:ℝ)^104
def squares (d : P) : ℝ := ∑ i, (d i)^2
def length3 (d : P) : ℝ := Real.sqrt (squares d)
def quad (H : Fin 3 → Fin 3 → ℝ) (d : P) : ℝ := ∑ i, ∑ j, d i * H i j * d j
private def lo : P := ![693/1000,542/1000,819/1000]
private def hi : P := ![694/1000,543/1000,820/1000]
private abbrev B := Icc lo hi

private theorem box (p : P) : p ∈ B ↔ CandidateBox p := by
  constructor
  · rintro ⟨l,u⟩
    exact ⟨⟨l 0,u 0⟩,⟨l 1,u 1⟩,⟨l 2,u 2⟩⟩
  · intro h
    constructor
    · intro i; fin_cases i
      · exact h.1.1
      · exact h.2.1.1
      · exact h.2.2.1
    · intro i; fin_cases i
      · exact h.1.2
      · exact h.2.1.2
      · exact h.2.2.2

private theorem margin (i : Fin 3) : lo i + 0.0001 < Numeric.seed i ∧ Numeric.seed i + 0.0001 < hi i := by
  have e := Numeric.seedMargin i
  fin_cases i <;> norm_num [Numeric.lowerMilli, lo, hi, Matrix.cons_val] at e ⊢ <;> exact e

private theorem sqNN (d : P) : 0 ≤ squares d := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
private theorem len_sq (d : P) : (length3 d)^2 = squares d := Real.sq_sqrt (sqNN d)
private theorem lenNN (d : P) : 0 ≤ length3 d := Real.sqrt_nonneg _
private theorem coord (d : P) (i : Fin 3) : |d i| ≤ length3 d :=
  Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (Finset.mem_univ i))

private theorem mono_ray {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) 1, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) :
    MonotoneOn f (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht; obtain ⟨v,hv,_⟩ := hf t ht; exact hv.continuousAt.continuousWithinAt
  · intro t ht; obtain ⟨v,hv,_⟩ := hf t (interior_subset ht); exact hv.differentiableAt.differentiableWithinAt
  · intro t ht; obtain ⟨v,hv,hn⟩ := hf t (interior_subset ht); simpa only [hv.deriv] using hn

private theorem ray_estimate (f g H : ℝ → ℝ) (L : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (H t) t)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, L ≤ H t) : f 0 + g 0 + L/2 ≤ f 1 ∧ L ≤ g 1 - g 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have m : MonotoneOn (fun t => g t-t*L) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨H t-L, ?_, sub_nonneg.mpr (hL t ht)⟩
    exact ((hg t ht).fun_sub ((hasDerivAt_id' t).mul_const L)).congr_deriv (by ring)
  have b (t) (ht : t ∈ Icc (0:ℝ) 1) : g 0+t*L ≤ g t := by
    have e := m h0 ht ht.1
    change g 0-0*L ≤ g t-t*L at e
    linarith
  have n : MonotoneOn (fun t => f t-t*g 0-t^2*(L/2)) (Icc (0:ℝ) 1) := by
    apply mono_ray
    intro t ht
    refine ⟨g t-g 0-t*L, ?_, by linarith [b t ht]⟩
    apply (HasDerivAt.fun_sub ((hf t ht).fun_sub ((hasDerivAt_id' t).mul_const (g 0))) (((hasDerivAt_id' t).pow 2).mul_const (L/2))).congr_deriv
    norm_num <;> ring
  have e := n h0 h1 zero_le_one
  change f 0-0*g 0-0^2*(L/2) ≤ f 1-1*g 0-1^2*(L/2) at e
  constructor <;> linarith [b 1 h1]

theorem criticalRoot (G : P → P →L[ℝ] ℝ) (H : P → Fin 3 → Fin 3 → ℝ) (v : P)
    (dF : ∀ x, CandidateBox x → HasFDerivAt F (G x) x)
    (dG : ∀ x d t, CandidateBox (x+t • d) → HasDerivAt (fun u : ℝ => G (x+u • d) d) (quad (H (x+t • d)) d) t)
    (hH : ∀ x, CandidateBox x → ∀ d, squares d ≤ quad (H x) d)
    (hv : ∀ d, G Numeric.seed d = ∑ i, v i*d i)
    (hs : squares v ≤ ε^2) :
    ∃ p, critical p ∧ (∀ q, critical q → q=p) ∧ ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104 := by
  classical
  have he : (0:ℝ) < ε := by norm_num [ε]
  have seedB : Numeric.seed ∈ B := ⟨fun i => by linarith [(margin i).1], fun i => by linarith [(margin i).2]⟩
  have cs (d : P) : |G Numeric.seed d| ≤ ε * length3 d := by
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg he.le (lenNN d)), sq_abs, mul_pow, len_sq, hv]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v d).trans (mul_le_mul_of_nonneg_right hs (sqNN d))
  have estimates (x y : P) (hx : x ∈ B) (hy : y ∈ B) :
      F x + G x (y-x) + squares (y-x)/2 ≤ F y ∧ squares (y-x) ≤ G y (y-x)-G x (y-x) := by
    let d := y-x
    let c := fun t : ℝ => x+t • d
    have inside (t : ℝ) (ht : t ∈ Icc 0 1) : CandidateBox (c t) := by
      apply (box _).mp
      have h := (convex_Icc lo hi : Convex ℝ B) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have eq : c t = (1-t) • x+t • y := by funext i; change x i+t*(y i-x i) = (1-t)*x i+t*y i; ring
      exact eq.symm ▸ h
    have path (t : ℝ) : HasDerivAt c d t := by
      exact (HasDerivAt.fun_add (hasDerivAt_const t x) ((hasDerivAt_id' t).smul_const d)).congr_deriv (by simp)
    have D := ray_estimate (fun t => F (c t)) (fun t => G (c t) d) (fun t => quad (H (c t)) d) (squares d)
      (fun t ht => (dF (c t) (inside t ht)).comp_hasDerivAt t (path t))
      (fun t ht => dG x d t (inside t ht)) (fun t ht => hH (c t) (inside t ht) d)
    simpa [c,d,add_comm] using D
  obtain ⟨p,hp,hmin⟩ := (isCompact_Icc : IsCompact B).exists_isMinOn ⟨Numeric.seed,seedB⟩
    (fun x hx => (dF x ((box x).mp hx)).continuousAt.continuousWithinAt)
  let d := p-Numeric.seed
  have e := estimates Numeric.seed p seedB hp
  have hmin' := isMinOn_iff.mp hmin Numeric.seed seedB
  have hdot := (abs_le.mp (cs d)).1
  have initial : length3 d ≤ 2*ε := by
    by_contra! hn
    have hp' : 0 < length3 d := by linarith
    have hz := mul_pos hp' (sub_pos.mpr hn)
    have e1 := e.1
    change F Numeric.seed + G Numeric.seed d + squares d/2 ≤ F p at e1
    nlinarith only [hz, len_sq d, hdot, hmin', e1]
  have nb : B ∈ 𝓝 p := by
    change Set.Icc lo hi ∈ 𝓝 p
    rw [← pi_univ_Icc]
    apply set_pi_mem_nhds Set.finite_univ
    intro i _
    have hi' := abs_le.mp ((coord d i).trans initial)
    change -(2*ε) ≤ p i-Numeric.seed i ∧ p i-Numeric.seed i ≤ 2*ε at hi'
    have sm : 2*ε < (0.0001:ℝ) := by norm_num [ε]
    have ll : lo i + 2*ε < Numeric.seed i := (add_lt_add_right sm _).trans (margin i).1
    have rr : Numeric.seed i + 2*ε < hi i := (add_lt_add_right sm _).trans (margin i).2
    exact Icc_mem_nhds (by linarith only [ll,hi'.1]) (by linarith only [rr,hi'.2])
  have pb := (box p).mp hp
  have dp := dF p pb
  have zp : G p = 0 := (hmin.isLocalMin nb).hasFDerivAt_eq_zero dp
  have narrow : length3 d ≤ ε := by
    have hz := e.2
    change squares d ≤ G p d-G Numeric.seed d at hz
    rw [zp] at hz
    change squares d ≤ 0-G Numeric.seed d at hz
    by_contra! hn
    have pp := mul_pos (he.trans hn) (sub_pos.mpr hn)
    nlinarith only [pp, len_sq d, hz, hdot]
  refine ⟨p,⟨pb.1,pb.2.1,pb.2.2,zp ▸ dp⟩,?_,fun i => (coord d i).trans narrow⟩
  intro q hq
  have qb : CandidateBox q := ⟨hq.1,hq.2.1,hq.2.2.1⟩
  have zq := (dF q qb).unique hq.2.2.2
  have eu := (estimates p q hp ((box q).mpr qb)).2
  rw [zp,zq] at eu
  have ez : squares (q-p) = 0 := le_antisymm (by simpa using eu) (sqNN _)
  funext i
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  simpa [length3,ez] using coord (q-p) i
#print axioms criticalRoot
end
end T20.CandidateRoot
