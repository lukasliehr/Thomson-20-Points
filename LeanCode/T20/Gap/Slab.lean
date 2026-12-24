import T20.Gap.Window
noncomputable section
namespace T20.Gap.Marked
open T20.Crossing (R)
open T20.GapOrdinary

structure Slab where
  a : Axis
  b : Axis
  t : Axis

namespace Slab
def r (d : Slab) := d.a.code 0
def s (d : Slab) := d.b.code 1
def c (d : Slab) := d.t.code 2

def patch (d : Slab) (w : Witness) (p : R) := p + correction w d.r d.s d.c

def blend (d : Slab) (w w' : Witness) (l u p q : R) :=
  (u-prodR d.c)*d.patch w p + (prodR d.c-l)*d.patch w' q

def negativeDet (d : Slab) := -detR (prodR d.c) (prodR d.r) (prodR d.s)

def Nonnegative (d : Slab) (f : R) := ∀ x y z : ℝ,
  x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
  d.negativeDet.val x y z ≤ 0 → 0 ≤ f.val x y z

theorem band {d : Slab} {w w' : Witness} {l u θ : ℝ}
    (ha : d.a.Covers (-1) θ) (hb : d.b.Covers (-1) 0.778) (ht : d.t.Covers l u)
    {L U p q : R} (hL : ∀ x y z, L.val x y z=l) (hU : ∀ x y z, U.val x y z=u)
    (hw : w ∈ witnesses) (hw' : w' ∈ witnesses)
    (hp : Unmarked w d.r d.s d.c p) (hq : Unmarked w' d.r d.s d.c q)
    (ok : d.Nonnegative (d.blend w w' L U p q)) : Band w w' l u θ := by
  intro t atT a atA b atB v hv
  obtain ⟨x,hx,rx,ex⟩ := Axis.cover ha atA
  obtain ⟨y,hy,sy,ey⟩ := Axis.cover hb atB
  obtain ⟨z,hz,cz,ez⟩ := Axis.cover ht atT
  have h₁ : d.r.val x y z=d.a.param x := Axis.code_val ha 0 x y z
  have h₂ : d.s.val x y z=d.b.param y := Axis.code_val hb 1 x y z
  have h₃ : d.c.val x y z=d.t.param z := Axis.code_val ht 2 x y z
  rw [←h₁] at rx ex
  rw [←h₂] at sy ey
  rw [←h₃] at cz ez
  have det : d.negativeDet.val x y z ≤ 0 := by
    rw [negativeDet,R.val_neg,det_val,prod_val,prod_val,prod_val,ez,ex,ey,←hv]
    exact neg_nonpos.mpr (sq_nonneg _)
  have val := ok x y z hx hy hz det
  rw [blend,R.val_add,R.val_mul,R.val_mul,R.val_sub,R.val_sub,hU,hL,prod_val,ez,
    patch,patch,sum_val hw hp x y z v rx sy cz,sum_val hw' hq x y z v rx sy cz,
    ex,ey,ez] at val
  apply nonneg_of_mul_nonneg_right _ (pow_pos (mul_pos (mul_pos rx sy) cz) 3)
  unfold mix
  linarith only [val]

#print axioms band
end Slab
end T20.Gap.Marked
