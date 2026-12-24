import T20.SepBernLift

namespace T20.Bern
open CAP CAP.Bernstein Finset

theorem bad_slim {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X x : ℕ} (hc : dominates P r X x = true)
    {u v : ℕ → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) {s : Bool}
    (h : Bad P X u v s) : Bad (slim P r) x u v s :=
  let ⟨f, he, hf, h₁, h₂⟩ := h
  let ⟨hx, hb⟩ := small_rep hr (Bool.and_eq_true_iff.mp hc).1
  have hcoords := coordinate_le hp hr hc f he hf
  have hphi := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv)
    (f := fun e => r.scale * slot r.width x e + P.A * cJ P.n e)
    (g := fun e => f e + r.scale*r.bias*cJ P.n e) hcoords
  have hp' : (0:ℝ) < r.scale := by exact_mod_cast hr.pos
  have hsize : (r.scale : ℝ) * Phi (P.n+1) (hwω P.n u v) (slot r.width x)
      + (P.A : ℝ)*Jv P.n u v ≤
      Phi (P.n+1) (hwω P.n u v) f + (r.scale : ℝ)*r.bias*Jv P.n u v := by
    simpa only [Phi_add, Phi_smul, Phi_cJ, Nat.cast_mul, Jv] using hphi
  have hw : Phi (P.n+1) (hwω P.n u v) (slot r.width x) ≤ (r.bias:ℝ) * Jv P.n u v :=
    le_of_mul_le_mul_left (by linarith only [hsize,h₁]) hp'
  have hs : s = true → Phi (P.n+1) (hwω P.n u v) (slot r.width x) < (r.bias:ℝ) * Jv P.n u v :=
    fun ht => lt_of_mul_lt_mul_left (by linarith only [hsize,h₂ ht]) hp'.le
  ⟨_, hx, hb, hw, hs⟩

theorem expand_safe {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X Y x y : ℕ} (hx : dominates P r X x = true) (hy : dominates P r Y y = true)
    (h : Safe (slim P r) x y) : Safe P X Y :=
  fun _ _ hu hv hX hY =>
    h _ _ hu hv (bad_slim hp hr hx hu hv hX) (bad_slim hp hr hy hu hv hY)

end T20.Bern
#print axioms T20.Bern.expand_safe

