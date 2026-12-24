import T20.SpokeChordLeaf
namespace T20.Bern.Spoke
open CAP CAP.Bernstein T20.Spoke
noncomputable section

inductive Branch where
  | skip
  | plain (p q : ℕ)
  | chord (line : Line)
  | fork (axis : ℕ) (left right : Branch)

def valid (P : Params) (μ : ℕ) : Branch → ℕ → ℕ → ℕ → Bool :=
  Branch.rec (motive:=fun _ => ℕ → ℕ → ℕ → Bool)
    (fun X Y Z => linearOK P X Y Z 0 1 0 0 1)
    (fun p q X Y Z => Nat.ble 1 p && linearOK P X Y Z p q 0 0 0)
    (fun line X Y Z => accepted P X Y Z μ line)
    (fun a _ _ left right X Y Z =>
      left (child P a 0 X) (child P a 0 Y) (child P a 0 Z) &&
      right (child P a 1 X) (child P a 1 Y) (child P a 1 Z))

def Goal (μ : ℕ) (x z : ℝ) := ∀ a b c : ℝ, Interval 0.2736 0.778 a →
    Interval 0.2736 0.778 b → Interval (-1) 0.778 c → Feasible a b c →
    z=GeometryC11Majorant.angleUpper a b c → 0≤x+((μ:ℝ)/2^48)*CaseGeometry.angle c a b
def Holds (P : Params) (μ X Y Z : ℕ) :=
    ∀ (u v : ℕ → ℝ), (∀ i,0≤u i) → (∀ i,0≤v i) → ∀ x y z : ℝ,
      Encloses P X u v (x*2^80) → Encloses P Y u v y → Encloses P Z u v (-z*2^80) →
      y≤0 → Goal μ x z

theorem join {P : Params} {μ X Y Z : ℕ} (hp : Pre P) (a : ℕ)
    (l : Holds P μ (child P a 0 X) (child P a 0 Y) (child P a 0 Z))
    (r : Holds P μ (child P a 1 X) (child P a 1 Y) (child P a 1 Z)) :
    Holds P μ X Y Z := by
  intro u v hu hv x y z hx hy hz neg
  have t := descend P hp a X hu hv hx
  have d := descend P hp a Y hu hv hy
  have c := descend P hp a Z hu hv hz
  by_cases side : u (min a 2) ≤ v (min a 2)
  · simp only [if_pos side] at t d c
    exact l _ _ hu t.1 x y z t.2 d.2 c.2 neg
  · simp only [if_neg side] at t d c
    exact r _ _ t.1 t.2.1 x y z t.2.2 d.2.2 c.2.2 neg

theorem valid_holds {P : Params} (hp : Pre P) (μ : ℕ) (tree : Branch) (X Y Z : ℕ)
    (ok : valid P μ tree X Y Z=true) : Holds P μ X Y Z := by
  induction tree generalizing X Y Z with
  | skip =>
    intro u v hu hv x y z hx hy hz neg
    have c := linear_sound (p:=0) (q:=1) (r:=0) (a:=0) (b:=1) hp hu hv hx hy hz ok
    norm_num at c
    exact False.elim (by linarith only [c,neg])
  | plain p q =>
    intro u v hu hv x y z hx hy hz neg a b c _ _ _ _ _
    obtain ⟨pp,test⟩ := Bool.and_eq_true_iff.mp ok
    have pos : (0:ℝ)<p := by exact_mod_cast (show 0<p from Nat.ble_eq.mp pp)
    have e := eliminate_gram (p:=p) (q:=q) (r:=0) (a:=0) (b:=0) hp hu hv hx hy hz neg test
    norm_num at e
    have px : 0≤x := nonneg_of_mul_nonneg_right (a:=(p:ℝ)) (by linarith only [e]) pos
    exact add_nonneg px (mul_nonneg (by positivity) (Real.arccos_nonneg _))
  | chord line =>
    intro u v hu hv x y z hx hy hz neg a b c ha hb hc gram eq
    exact accepted_sound (μ:=μ) (l:=line) hp hu hv hx hy hz neg ok ha hb hc gram eq
  | fork axis l r ih jh =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    exact join hp axis (ih _ _ _ one) (jh _ _ _ two)
#print axioms valid_holds
end
end T20.Bern.Spoke
