import T20.Contact.SortedSign
namespace T20.Counts.Code
open CAP.Bernstein Rank Rank.Fraction
noncomputable section

theorem lift_back (a : Fraction) {P : Params} {X c d : ℕ} (cp : 0<c)
    (h : a.liftOk P X c d = true) {x y z : ℝ} (v : 0 ≤ val x y z a) : 0 ≤ pEval P X x y z := by
  have dp : (0:ℝ)<a.den := by exact_mod_cast a.pos
  have n : 0≤a.num.value x y z := by simpa only [zero_mul] using (le_div_iff₀ dp).mp v
  have t := Separation.Poly.check_sound (Bool.and_eq_true_iff.mp h).2 x y z
  rw [Separation.Poly.Expr.v_mul,Separation.Poly.Expr.v_lit] at t
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (Nat.cast_nonneg d) n).trans_eq t)
    (by exact_mod_cast cp : (0:ℝ)<c)

theorem bind_back {P : Params} {X d : ℕ} (a : Fraction) (h : bindOK a P X d = true)
    {x y z : ℝ} (v : 0 ≤ val x y z a) : 0 ≤ pEval P X x y z :=
  lift_back a (d:=d / Nat.gcd a.den d) (c:=a.den / Nat.gcd a.den d)
    (Nat.div_pos (Nat.gcd_le_left d a.pos) (Nat.gcd_pos_of_pos_left d a.pos)) h v

private theorem included {x : ℝ} (h : 0≤x ∧ x≤1) :
    (span false).contains (Bern.arg (span false) x) := by
  norm_num [span,Bern.Span.contains,Bern.arg,Bern.width]
  constructor <;> linarith only [h.1,h.2]

/-- Recover the full-box Bernstein sign statement from the ordered replay. -/
theorem full_sign {D : Data} {M : Constants} (ch : ChartOK D) (hb : Bind M D)
    {P : Params} {X Y d : ℕ} (hd : 0<d) (hc : Bern.ConeOK P Y d (span false) (span false) (span false))
    (hs : OrderedSign P X Y) (heat : bindOK (expr D M false false false) P X d = true) :
    Bern.Sign P X Y := by
  intro x y z hx hy hz det
  have ev := (Bern.agrees_eval _ _ _ _ hc.1 hc.2.2.2.2 x y z).trans
    (Bern.cone_eval _ _ _ _ x y z)
  have neg : -(10^9*(d:ℝ)) < 0 := by exact neg_neg_of_pos (by positivity)
  have g := nonneg_of_mul_nonpos_right
    (((ev.symm).trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) det))) neg
  have r := sorted_check ch hb hc hs heat _ _ _ (included hx) (included hy) (included hz) g
  apply bind_back _ heat
  rw [expr,slack_val _ _ _ _ _ _ _ _ ch hb]
  exact r
#print axioms full_sign
end
end T20.Counts.Code
