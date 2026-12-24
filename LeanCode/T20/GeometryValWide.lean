import T20.GeometryValCode
import T20.SepBernNarrow

/-! The exact fractions may carry factors that cancel in the final table.
Repack the same coefficients at larger spacing for this one identity. -/
noncomputable section
namespace T20.Valence.Wide
open CAP CAP.Bernstein Rank

def wide (W : ℕ) (P : Params) := {P with V := W}

def table (W : ℕ) (P : Params) (p : ℕ) := Bern.repack P.V W 14 (cube P.n) p

def agree (W : ℕ) (D : Data) (a b c : Cl) (P : Params) (p scale : ℕ) : Bool :=
  Nat.ble 1 P.V && Nat.blt P.aH W && Nat.ble (cube P.n) (2^14) &&
    dataOk P p && Render.checks D a b c (wide W P) (table W P p) scale

theorem evals {W : ℕ} {P : Params} {p : ℕ} (hP : 1 ≤ P.V) (hw : P.aH < W)
    (hm : cube P.n ≤ 2^14) (hp : dataOk P p = true) (x y z : ℝ) :
    pEval (wide W P) (table W P p) x y z = pEval P p x y z := by
  have he := (data_rep P p hP hp).1.1
  have hk := (data_rep P p hP hp).1.2
  have htab : table W P p = packSum W (cube P.n) (slot P.V p) := by
    exact (congrArg (Bern.repack P.V W 14 (cube P.n)) he).trans
      (Bern.repack_spec P.V W 14 (cube P.n) (slot P.V p) hm (fun _ _ => slot_lt _ _ _))
  have hslot (i : ℕ) (hi : i < cube P.n) : slot W (table W P p) i = slot P.V p i := by
    rw [htab]
    exact slot_packSum W (cube P.n) (slot P.V p) (fun u hu => (hk u hu).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hw)) i hi
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun i hi => ?_
  have hijk : i + (P.n + 1) * (j + (P.n + 1) * k) < cube P.n := by
    simpa only [cube, Nat.mul_eq, Nat.succ_eq_add_one, mul_assoc] using
      digit_lt (Finset.mem_range.mp hi) (digit_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk))
  simp only [coef, wide, hslot _ hijk]

theorem sound {W : ℕ} {P : Params} {p scale : ℕ} {D : Data} {a b c : Cl}
    (hf : Render.Fits D) (ht : agree W D a b c P p scale = true)
    (hg : Bern.GramValid P p (D.spans (edge a b)) (D.spans (edge a c)) (D.spans (edge b c))) :
    D.Checked a b c := by
  simp only [agree, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
  refine Render.checked D hf a b c ht.2 ?_
  intro Y ha i j k hu hv hw
  rw [evals ht.1.1.1.1 ht.1.1.1.2 ht.1.1.2 ht.1.2]
  exact hg Y ha i j k hu hv hw

end T20.Valence.Wide

