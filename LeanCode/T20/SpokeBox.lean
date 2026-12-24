import T20.SpokeBranch
namespace T20.Bern.Spoke
open CAP CAP.Bernstein
noncomputable section

structure UnitBox (P : Params) : Prop where
  q : P.q1=1 ∧ P.q2=1 ∧ P.q3=1
  w : P.w1=1 ∧ P.w2=1 ∧ P.w3=1
  o : P.o1=P.c1 ∧ P.o2=P.c2 ∧ P.o3=P.c3

structure Input (P : Params) (r : Compression) (X x : ℕ) : Prop where
  root : rootOk P X=true
  reduce : dominates P r (rootX P X) x=true

def low (s t w : ℝ) (a : ℕ) := 1 - (if a=0 then s else if a=1 then t else w)
def high (s t w : ℝ) (a : ℕ) := if a=0 then s else if a=1 then t else w

theorem enclosure {P : Params} {r : Compression} {X x : ℕ}
    (un : UnitBox P) (cap : Capacity P r) (check : Input P r X x) {s t w : ℝ}
    (hl : ∀ i,0 ≤ low s t w i) (hh : ∀ i,0 ≤ high s t w i) :
    Encloses (slim P r) x (low s t w) (high s t w) (pEval P X s t w / r.scale) := by
  have hp := (rootOk_eq P X check.root).1
  apply slim_encloses hp cap check.reduce hl hh
  refine root_encloses P X check.root s t w s t w ?_ ?_ ?_ un.q
  · rw [un.q.1,un.w.1,un.o.1];push_cast;ring
  · rw [un.q.2.1,un.w.2.1,un.o.2.1];push_cast;ring
  · rw [un.q.2.2,un.w.2.2,un.o.2.2];push_cast;ring

def BoxAngle (P : Params) (scale X Y Z μ : ℕ) :=
  ∀ s t w : ℝ,0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 → pEval P Y s t w ≤ 0 →
    Goal μ (pEval P X s t w / scale) (-(pEval P Z s t w)/scale)

theorem check_angle {P : Params} {r : Compression} {X Y Z x y z μ scale : ℕ}
    (unit : UnitBox P) (capacity : Capacity P r) (sc : scale=r.scale*2^80)
    (xs : Input P r X x) (ys : Input P r Y y) (zs : Input P r Z z)
    (h : Holds (slim P r) μ x y z) : BoxAngle P scale X Y Z μ := by
  intro s t w ps qs pt qt pw qw det
  have lo : ∀ i,0 ≤ low s t w i := by
    intro i;unfold low;split_ifs <;> exact sub_nonneg.mpr (by assumption)
  have hi : ∀ i,0 ≤ high s t w i := by intro i;unfold high;split_ifs <;> assumption
  have px := enclosure unit capacity xs lo hi
  have py := enclosure unit capacity ys lo hi
  have pz := enclosure unit capacity zs lo hi
  have e (u : ℝ) : u/scale*2^80 = u/r.scale := by rw [sc];push_cast;ring
  exact h _ _ lo hi _ _ _ (by rw [e];exact px) py (by rw [neg_div,neg_neg,e];exact pz)
    (div_nonpos_of_nonpos_of_nonneg det (Nat.cast_nonneg _))
#print axioms check_angle
end
end T20.Bern.Spoke
