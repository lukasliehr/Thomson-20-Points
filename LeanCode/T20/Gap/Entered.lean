import T20.Gap.Fees

namespace T20.Gap.Marked
noncomputable section
open T20.Crossing (R)
open T20.GapOrdinary

def apertureR (r s c : R) :=
  let a := prodR r
  let b := prodR s
  let t := prodR c
  (b-t*a)*(s*c)^3+(a-t*b)*(r*c)^3+((R.nat 1+t)*c^2*(r*s)^3).divide 18

def extra (w : Witness) (v : Radial.Table) (r s c : R) :=
  let a := prodR r
  let b := prodR s
  let t := prodR c
  let mass := (r*s*c)^3
  mass*gains w t a b + mass*gains w t b a +
    mass*(R.nat 1140*s52 w.tau + R.nat 2*v.small t).divide 18 +
    s52 w.opening*apertureR r s c

theorem extra_val {w : Witness} {v : Radial.Table} (hw : w ∈ witnesses)
    (hv : feeOK w v=true) (r s c : R) (x y z : ℝ) :
    (extra w v r s c).val x y z = (correction w r s c).val x y z := by
  simp only [extra,apertureR,correction,R.val_mul,R.val_add,R.val_nat,
    R.val_div _ _ (by decide : 0 < 18),Nat.cast_ofNat, Nat.cast_one,
    Radial.Table.small_eq,feeOK_val hv,gains_val hw _ _ _ _ _ _ 0,bonus_val hw _ _ _ _ _ _ 0,bonus]
  ring

structure Endpoint (w : Witness) where
  radial : Radial.Table
  fee : Radial.Table
  base : radial.check w = true
  cost : feeOK w fee = true

def entered {w : Witness} (e : Endpoint w) (d : Slab) :=
  reroot w e.radial d.r d.s d.c + extra w e.fee d.r d.s d.c

def combined {i j : Fin 8} (d : Slab) (e : Endpoint (row i)) (f : Endpoint (row j)) (l u : ℤ) :=
  (milli u-prodR d.c)*entered e d + (prodR d.c-milli l)*entered f d

theorem Axis.Covers.positive {p : Axis} {l u : ℝ} (h : p.Covers l u) (i : Fin 3)
    {x y z : ℝ} (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1)
    (c : z ∈ Set.Icc (0:ℝ) 1) : 0 < (p.code i).val x y z := by
  have ni : 0 ≤ ![x,y,z] i := by fin_cases i; exact a.1; exact b.1; exact c.1
  rw [Axis.code_val h,param]
  exact div_pos (add_pos_of_pos_of_nonneg (by exact_mod_cast h.start)
    (mul_nonneg (Nat.cast_nonneg _) ni)) (by exact_mod_cast h.den)

theorem entered_val {w : Witness} (hw : w ∈ witnesses) (e : Endpoint w) (d : Slab)
    {x y z : ℝ} (hr : 0 < d.r.val x y z) (hs : 0 < d.s.val x y z) (hc : 0 < d.c.val x y z) :
    (entered e d).val x y z =
      (d.patch w (Compact.program w d.r d.s d.c)).val x y z := by
  rw [entered,Slab.patch,R.val_add,R.val_add,extra_val hw e.cost,
      reroot_ok e.base _ _ _ x y z hr hs hc, Compact.program_val _ _ _ _ x y z hr hs hc]

theorem original {i j : Fin 8} {d : Slab} {l u : ℤ} {θ : ℝ}
    (ha : d.a.Covers (-1) θ) (hb : d.b.Covers (-1) 0.778)
    (ht : d.t.Covers ((l:ℝ)/1000) ((u:ℝ)/1000))
    {e : Endpoint (row i)} {f : Endpoint (row j)}
    (h : d.Nonnegative (combined d e f l u)) : d.Nonnegative (full d i j l u) := by
  intro x y z a b c neg
  have hr := ha.positive 0 a b c
  have hs := hb.positive 1 a b c
  have hc := ht.positive 2 a b c
  have ok := h x y z a b c neg
  rw [combined,R.val_add,R.val_mul,R.val_mul,
    entered_val (row_mem i) e d hr hs hc,entered_val (row_mem j) f d hr hs hc] at ok
  rw [full,Slab.blend,R.val_add,R.val_mul,R.val_mul]
  exact ok

#print axioms original
end
end T20.Gap.Marked
