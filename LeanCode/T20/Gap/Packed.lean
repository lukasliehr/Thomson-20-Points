import T20.Gap.Slab
import T20.GapOrdinary.Compact
import T20.V16.Signed
noncomputable section
namespace T20.Gap.Marked
open T20.Crossing (R)
open T20.GapOrdinary CAP.Bernstein T20.Separation.Poly T20.CrossStretch

def packed (f : R) (P : Params) (data den : ℕ) :=
  signedCheck P data (stretch den f.den) (Expr.lit (stretch f.den den) * f.num)

theorem packed_val {f : R} {P : Params} {data den : ℕ}
    (hd : 0 < den) (h : packed f P data den = true) (x y z : ℝ) :
    f.val x y z = pEval P data x y z / (den:ℝ) :=
  R.agreesR_sound hd (signed_sound h) x y z

/-- The slack and determinant can be cleared using independent positive scales. -/
theorem Slab.of_packed {d : Slab} {f : R} {P : Params} {X Y D E : ℕ}
    (hd : 0 < D) (he : 0 < E) (hx : packed f P X D = true)
    (hy : packed d.negativeDet P Y E = true)
    (sign : Bern.Sign P X Y) : d.Nonnegative f := by
  intro x y z mx my mz det
  rw [packed_val he hy] at det
  rw [packed_val hd hx]
  refine div_nonneg (sign x y z mx my mz ?_) (Nat.cast_nonneg D)
  have hp : 0 < (E:ℝ) := by exact_mod_cast he
  simpa only [zero_mul] using (div_le_iff₀ hp).mp det

def milli (k : ℤ) := R.divide (R.int k) 1000

theorem milli_val (k : ℤ) (x y z : ℝ) : (milli k).val x y z = (k:ℝ)/1000 := by
  rw [milli,R.val_div _ _ (by decide : 0 < 1000),R.val_int,Nat.cast_ofNat]

def full (d : Slab) (i j : Fin 8) (l u : ℤ) :=
  d.blend (row i) (row j) (milli l) (milli u)
    (Compact.program (row i) d.r d.s d.c) (Compact.program (row j) d.r d.s d.c)

theorem full_band {d : Slab} {i j : Fin 8} {l u : ℤ} {θ : ℝ}
    (ha : d.a.Covers (-1) θ) (hb : d.b.Covers (-1) 0.778)
    (ht : d.t.Covers ((l:ℝ)/1000) ((u:ℝ)/1000))
    (ok : d.Nonnegative (full d i j l u)) :
    Band (row i) (row j) ((l:ℝ)/1000) ((u:ℝ)/1000) θ :=
  Slab.band ha hb ht (milli_val l) (milli_val u) (row_mem i) (row_mem j)
    (Compact.program_val _ _ _ _) (Compact.program_val _ _ _ _) ok

#print axioms Slab.of_packed
#print axioms full_band
end T20.Gap.Marked
