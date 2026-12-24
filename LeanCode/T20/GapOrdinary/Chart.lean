import T20.GapOrdinary.Program
import T20.Gap.Ranges

/-! Parameterize every admissible product by a rescaled positive chord. -/
noncomputable section
namespace T20.GapOrdinary
open T20.Crossing (R)
open Gap Bern

def chord (u : ℝ) := (666 + 1334*u)/1000
def coordinate (u : ℝ) := (Real.sqrt (2-2*u)*1000 - 666)/1334
def chordR (i : Fin 3) := (R.nat 666 + R.nat 1334 * R.onevar i).divide 1000
def chart (w : Witness) := program w (chordR 0) (chordR 1) (chordR 2)

theorem chord_val (i : Fin 3) (x y z : ℝ) :
    (chordR i).val x y z = chord (![x,y,z] i) := by
  simp only [chordR, R.val_div _ _ (by decide : 0 < 1000), R.val_add, R.val_mul,
    R.val_nat, R.val_var, Nat.cast_ofNat, chord]

theorem chord_coordinate (x : ℝ) :
    chord (coordinate x) = Real.sqrt (2-2*x) := by
  simp only [chord, coordinate]
  ring

theorem chord_pos {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : 0 < chord x := by
  unfold chord
  linarith [h.1]

theorem coordinate_mem {x : ℝ} (h : x ∈ Set.Icc (-1:ℝ) 0.778) :
    coordinate x ∈ Set.Icc (0:ℝ) 1 := by
  have H := Real.sq_sqrt (by linarith [h.2] : 0 ≤ 2-2*x)
  change 0 ≤ (Real.sqrt (2-2*x)*1000-666)/1334 ∧ (Real.sqrt (2-2*x)*1000-666)/1334 ≤ 1
  constructor <;> nlinarith [h.1, h.2, Real.sqrt_nonneg (2-2*x)]

theorem product_coordinate {x : ℝ} (h : x ∈ Set.Icc (-1:ℝ) 0.778) :
    productAt (chord (coordinate x)) = x := by
  rw [chord_coordinate, productAt, Real.sq_sqrt (by linarith [h.2] : 0 ≤ 2-2*x)]
  ring

theorem chart_val (w : Witness) (x y z : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (chart w).val x y z = (chord x * chord y * chord z)^3 *
      slack w (productAt (chord x)) (productAt (chord y)) (productAt (chord z)) := by
  have e0 : (chordR 0).val x y z = chord x := chord_val 0 x y z
  simpa only [chart, e0, show (chordR 1).val x y z = chord y from chord_val 1 x y z,
      show (chordR 2).val x y z = chord z from chord_val 2 x y z] using
    program_val w (chordR 0) (chordR 1) (chordR 2) x y z
      (e0.symm ▸ chord_pos hx)
      ((show (chordR 1).val x y z = chord y from chord_val 1 x y z).symm ▸ chord_pos hy)
      ((show (chordR 2).val x y z = chord z from chord_val 2 x y z).symm ▸ chord_pos hz)

/-- Positivity of the cleared polynomial on its Gram-feasible box. -/
def Nonnegative (w : Witness) := ∀ x y z : ℝ, x ∈ Set.Icc (0:ℝ) 1 →
    y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
    0 ≤ det (productAt (chord x)) (productAt (chord y)) (productAt (chord z)) →
    0 ≤ (chart w).val x y z

theorem ordinary {w : Witness} (h : Nonnegative w) : Ordinary w :=
  fun x y z hx hy hz hd =>
    let sx := coordinate_mem hx
    let sy := coordinate_mem hy
    let sz := coordinate_mem hz
    have gram : 0 ≤ det (productAt (chord (coordinate x))) (productAt (chord (coordinate y)))
        (productAt (chord (coordinate z))) := by
      simpa only [product_coordinate hx, product_coordinate hy, product_coordinate hz] using hd
    have mul := (h _ _ _ sx sy sz gram).trans_eq (chart_val w _ _ _ sx sy sz)
    have pos := pow_pos (mul_pos (mul_pos (chord_pos sx) (chord_pos sy)) (chord_pos sz)) 3
    by simpa only [product_coordinate hx, product_coordinate hy, product_coordinate hz] using
      (nonneg_of_mul_nonneg_right mul pos)

theorem all_ordinary (h : ∀ i, Nonnegative (Gap.row i)) :
    ∀ i, Ordinary (Gap.row i) := fun i => ordinary (h i)

#print axioms all_ordinary

end T20.GapOrdinary
