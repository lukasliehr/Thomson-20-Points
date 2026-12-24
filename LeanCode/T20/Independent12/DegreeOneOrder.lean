import T20.GeometryHullDegreeT1Data
import T20.V16.FullSign
import T20.V16.Identity1

noncomputable section
namespace T20.V16.Code
open CAP.Bernstein Rank Rank.Fraction

def PairSign (P : Params) (A B : ℕ) : Prop :=
  ∀ x y z : ℝ, (0≤x ∧ x≤1) → (0≤y ∧ y≤1) → (0≤z ∧ z≤1) → x≤y →
    pEval P B x y z ≤ 0 → 0 ≤ pEval P A x y z

theorem both_orders {D : Data} {M : Constants} (ch : ChartOK D) (hb : Bind M D)
    {P : Params} {X Y d : ℕ} (_hd : 0<d) (hc : V16.ConeOK P Y d (span false) (span false) (span true))
    (hs : PairSign P X Y) (heat : bindOK (expr D M false false true) P X d = true) :
    V16.Sign P X Y := by
  intro x y z hx hy hz det
  by_cases xy : x ≤ y
  · exact hs x y z hx hy hz xy det
  have e (u v : ℝ) := (Bern.agrees_eval _ _ _ _ hc.1 hc.2.2.2.2 u v z).trans
    (V16.cone_eval _ _ _ _ u v z)
  have swap : pEval P Y y x z = pEval P Y x y z := by
    apply mul_left_cancel₀ (show ((10^12 : ℕ):ℝ) ≠ 0 by positivity)
    rw [e y x, e x y]
    unfold Bern.det
    ring
  have qty := hs y x z hy hx hz (le_of_not_ge xy) (swap.trans_le det)
  have t := lift_sound _ _ _ (a := expr D M false false true) (c := (expr D M false false true).den /
    Nat.gcd (expr D M false false true).den d) (d := d / Nat.gcd (expr D M false false true).den d)
    heat qty
  apply bind_back _ heat
  rw [expr,slack_val _ _ _ _ _ _ _ _ ch hb] at t ⊢
  simp only [Input.point,chart] at t ⊢
  exact t.trans_eq (D.swap12 _ _ _)

#print axioms both_orders
end T20.V16.Code

namespace T20.Bern.HullDegreeT1.Fresh
open CAP.Bernstein Sorted
set_option maxRecDepth 150000
set_option maxHeartbeats 0

/-- Only the first two coordinates are comparable. On the third
axis use a constant auxiliary bin at one, retaining the original real
weights of that coordinate in the polynomial evaluation. -/
def pairOrigin : Region := fun i => if i=2 then ⟨1,1,1⟩ else base

theorem sign_of_pair (tree : SafeOn small pairOrigin lo aux) :
    V16.Code.PairSign box slack negDet := by
  intro x y z hx hy hz xy det
  let w : ℕ → ℝ := fun a => if a=0 then x else if a=1 then y else z
  let u : ℕ → ℝ := fun a => 1-w a
  have hv : ∀ a,0≤w a := by intro a; dsimp [w];split_ifs <;> first | exact hx.1 | exact hy.1 | exact hz.1
  have hu : ∀ a,0≤u a := by intro a; dsimp [u,w];split_ifs <;> linarith only [hx.2,hy.2,hz.2]
  have g : Guard pairOrigin u w := by
    refine ⟨fun i => if i=2 then 1 else w i,?_,?_,fun i=>?_⟩
    · exact xy
    · exact hy.2
    · by_cases h : i=2
      · simp [h,pairOrigin,u,Bin.At]
      · simp [h,pairOrigin,u,Bin.At,base]
  have e1 : box.q1*x=box.c1+box.w1*x-box.o1 := by simp [box]
  have e2 : box.q2*y=box.c2+box.w2*y-box.o2 := by simp [box]
  have e3 : box.q3*z=box.c3+box.w3*z-box.o3 := by simp [box]
  by_contra! bad
  have X := root_bad box slack rootX_ok x y z x y z e1 e2 e3 true bad.le (fun _ => bad)
  have Y := root_bad box negDet rootY_ok x y z x y z e1 e2 e3 false det (by simp)
  exact tree u w hu hv g (bad_slim pre cap dominance₁ hu hv X) (bad_slim pre cap dominance₂ hu hv Y)

theorem cone : V16.ConeOK box negDet scale (V16.span false) (V16.span false) (V16.span true) := by
  unfold V16.ConeOK
  decide +kernel

theorem sign_of_ordered_tree (tree : SafeOn small pairOrigin lo aux) :
    V16.Sign box slack negDet :=
  V16.Code.both_orders V16.Code.chartH V16.Code.bh (by decide : 0 < scale) cone
    (sign_of_pair tree) V16.Code.matchedH1
#print axioms sign_of_ordered_tree
end T20.Bern.HullDegreeT1.Fresh
