import T20.BernsteinSorted
import T20.Contact.CountBind

namespace T20.Counts.Code
open CAP.Bernstein Rank.Fraction Bern.Sorted
noncomputable section

def OrderedSign (P : Params) (A B : ℕ) : Prop :=
  ∀ x y z : ℝ, (0≤x ∧ x≤1) → (0≤y ∧ y≤1) → (0≤z ∧ z≤1) → x≤y → y≤z →
    pEval P B x y z ≤ 0 → 0 ≤ pEval P A x y z

theorem unorder (D : Data)
    (h : ∀ x y z : ℝ, x≤y → y≤z → D.Compare ⟨false,x⟩ ⟨false,y⟩ ⟨false,z⟩) :
    sorted D false false false := by
  have hx (x y z : ℝ) (he : x≤y) : D.Compare ⟨false,x⟩ ⟨false,y⟩ ⟨false,z⟩ :=
    (le_total y z).elim (fun q => h _ _ _ he q)
      fun q => D.compare23 ((le_total x z).elim
        (fun p => h _ _ _ p q) fun p => D.compare12 (h _ _ _ p he))
  exact fun x y z => (le_total x y).elim (hx x y z) fun e => D.compare12 (hx y x z e)

theorem sorted_check {D : Data} {M : Constants} (hchart : ChartOK D) (hb : Bind M D)
    {P : Params} {X Y d : ℕ} (hc : Bern.ConeOK P Y d (span false) (span false) (span false))
    (hs : OrderedSign P X Y) (heat : bindOK (expr D M false false false) P X d = true) :
    sorted D false false false := by
  apply unorder D
  intro x y z xy yz h1 h2 h3 hd
  obtain ⟨h0,wa,wb,wc,hok⟩ := hc
  obtain ⟨hx,ex⟩ := Bern.Span.param wa (show (span false).contains x from h1)
  obtain ⟨hy,ey⟩ := Bern.Span.param wb (show (span false).contains y from h2)
  obtain ⟨hz,ez⟩ := Bern.Span.param wc (show (span false).contains z from h3)
  have mono {u v : ℝ} (h : u≤v) : (span false).coord u ≤ (span false).coord v :=
    div_le_div_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)
  have hpos := hs _ _ _ hx hy hz (mono xy) (mono yz)
    (Bern.negDet_le h0 hok (by rw [ex,ey,ez];exact hd))
  have e := lift_sound _ _ _ (a := expr D M false false false) (c := (expr D M false false false).den /
    Nat.gcd (expr D M false false false).den d) (d := d / Nat.gcd (expr D M false false false).den d) heat hpos
  rw [expr, slack_val _ _ _ _ _ _ _ _ hchart hb] at e
  simpa [Input.point,chart,ex,ey,ez] using e

#print axioms sorted_check
end
end T20.Counts.Code
