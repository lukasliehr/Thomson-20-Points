import T20.GapOrdinary.Order
import T20.Contact.FullSign
import T20.CapPending
import T20.GeometryPoleStrongT3Data

noncomputable section
namespace T20.Independent12
open CAP.Bernstein Bern Rank Rank.Fraction Dummy

theorem slack_iff (D : Dummy.Certificate) (fit : Valence.Render.Fits D.data)
    {W : ℕ} {P : Params} {p sc : ℕ} (h : Dummy.Render.test D 1 1 1 W P p sc = true)
    (x y z : ℝ) : 0 ≤ pEval P p x y z ↔
      0 ≤ D.slack 1 1 1 (Bern.arg (D.data.spans (Valence.edge 1 1)) x)
        (Bern.arg (D.data.spans (Valence.edge 1 1)) y)
        (Bern.arg (D.data.spans (Valence.edge 1 1)) z) := by
  simp only [Dummy.Render.test,Dummy.Render.front,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  rw [← Dummy.Render.v_expr D x y z fit 1 1 1,
    ← Dummy.Wide.evals h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 x y z]
  constructor
  · exact lift_sound _ _ _ h.2
  · exact Counts.Code.lift_back _
      (Nat.div_pos (Nat.gcd_le_left sc (Dummy.Render.expr D 1 1 1).pos)
        (Nat.gcd_pos_of_pos_left sc (Dummy.Render.expr D 1 1 1).pos)) h.2

theorem gram_iff {P : Params} {Y d : ℕ} {s : Span} (hd : 0 < d)
    (h : ConeOK P Y d s s s) (x y z : ℝ) :
    pEval P Y x y z ≤ 0 ↔ 0 ≤ det (arg s x) (arg s y) (arg s z) := by
  have e := (agrees_eval _ _ _ _ h.1 h.2.2.2.2 x y z).trans
    (cone_eval _ _ _ _ x y z)
  have neg : -(10^9*(d:ℝ)) < 0 := by exact neg_neg_of_pos (by positivity)
  constructor
  · exact fun a => nonneg_of_mul_nonpos_right
      (e.symm.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) a)) neg
  · intro a
    exact nonpos_of_mul_nonpos_right
      (e.trans_le (mul_nonpos_of_nonpos_of_nonneg neg.le a)) (by positivity)

theorem all_sign (D : Dummy.Certificate) (fit : Valence.Render.Fits D.data)
    {W : ℕ} {P : Params} {X Y sc : ℕ} {s : Span} (hd : 0 < sc)
    (gram : ConeOK P Y sc s s s)
    (slack : Dummy.Render.test D 1 1 1 W P X sc = true)
    (ordered : Counts.Code.OrderedSign P X Y) : Sign P X Y := by
  let B (x y z : ℝ) := (0≤x ∧ x≤1) → (0≤y ∧ y≤1) → (0≤z ∧ z≤1) →
    pEval P Y x y z ≤ 0 → 0 ≤ pEval P X x y z
  have left {x y z : ℝ} (a : B y x z) : B x y z := by
    intro hx hy hz g
    have gy := (gram_iff hd gram y x z).mpr
      (by rw [GapOrdinary.det12]; exact (gram_iff hd gram x y z).mp g)
    have ss := (slack_iff D fit slack y x z).mp (a hy hx hz gy)
    apply (slack_iff D fit slack x y z).mpr
    simpa only [Dummy.Certificate.slack,Dummy.Certificate.mixed,add_comm,add_left_comm,add_assoc] using ss
  have right {x y z : ℝ} (a : B x z y) : B x y z := by
    intro hx hy hz g
    have gz := (gram_iff hd gram x z y).mpr
      (by rw [GapOrdinary.det23]; exact (gram_iff hd gram x y z).mp g)
    have ss := (slack_iff D fit slack x z y).mp (a hx hz hy gz)
    apply (slack_iff D fit slack x y z).mpr
    simpa only [Dummy.Certificate.slack,Dummy.Certificate.mixed,add_comm,add_left_comm,add_assoc] using ss
  have core (x y z : ℝ) (h : x≤y) (k : y≤z) : B x y z :=
    fun hx hy hz => ordered x y z hx hy hz h k
  have first (x y z : ℝ) (e : x ≤ y) : B x y z :=
    (le_total y z).elim (fun q => core _ _ _ e q)
      fun q => right ((le_total x z).elim
        (fun p => core _ _ _ p q) fun p => left (core _ _ _ p e))
  exact fun x y z => (le_total x y).elim (first x y z) fun p => left (first y x z p)
#print axioms all_sign
end T20.Independent12

namespace T20.Bern.PoleStrongT3.Fresh
open CAP.Bernstein Sorted
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem sorted_sign (tree : SafeOn small origin lo aux) :
    Counts.Code.OrderedSign box slack negDet := by
  intro x y z hx hy hz xy yz det
  let w : ℕ → ℝ := fun a => if a=0 then x else if a=1 then y else z
  let u : ℕ → ℝ := fun a => 1-w a
  have hv : ∀ a,0≤w a := by intro a; dsimp [w];split_ifs <;> first | exact hx.1 | exact hy.1 | exact hz.1
  have hu : ∀ a,0≤u a := by intro a; dsimp [u,w];split_ifs <;> linarith only [hx.2,hy.2,hz.2]
  have g : Guard origin u w := by
    refine ⟨w,?_,?_,fun i=>?_⟩
    · exact xy
    · exact yz
    · simp [u,origin,Bin.At,base]
  have e1 : box.q1*x=box.c1+box.w1*x-box.o1 := by simp [box]
  have e2 : box.q2*y=box.c2+box.w2*y-box.o2 := by simp [box]
  have e3 : box.q3*z=box.c3+box.w3*z-box.o3 := by simp [box]
  by_contra! bad
  have X := root_bad box slack rootX_ok x y z x y z e1 e2 e3 true bad.le (fun _ => bad)
  have Y := root_bad box negDet rootY_ok x y z x y z e1 e2 e3 false det (by simp)
  exact tree u w hu hv g (bad_slim pre cap dominance₁ hu hv X) (bad_slim pre cap dominance₂ hu hv Y)

theorem sign_of_ordered_tree (tree : SafeOn small origin lo aux) : Sign box slack negDet :=
  T20.Independent12.all_sign Dummy.cap805 Dummy.fits805 (by decide : 0 < scale)
    Dummy.ordinaryCone Dummy.checked805_3 (sorted_sign tree)
#print axioms sign_of_ordered_tree
end T20.Bern.PoleStrongT3.Fresh
