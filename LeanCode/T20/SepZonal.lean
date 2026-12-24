import T20.SepKronecker
import T20.SepHarmonicBase

/-!
# Checked Legendre additions for the histogram

The integral numerator and its radial columns are untrusted data.
Substituting the three variables into a large integer checks the addition
identity using the same coefficient theorem as the separation bounds.
The real phase and positivity proof is independent of the degree.
-/
noncomputable section
namespace T20.Rank.Zonal
open Separation
open Separation.Poly
open scoped RealInnerProductSpace

def eval (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a + x * eval x l

def const (a : ℤ) : Expr := .lit a.toNat - .lit (-a).toNat
def poly (x : Expr) : List ℤ → Expr
  | [] => .lit 0
  | a::l => const a + x * poly x l

theorem sub_value (a b : Expr) (x y z : ℝ) :
    (a-b).value x y z = a.value x y z - b.value x y z :=
  (Expr.v_add a (-b) x y z).trans (by rw [Expr.v_neg, sub_eq_add_neg])

theorem const_value (a : ℤ) (x y z : ℝ) : (const a).value x y z = a := by
  simpa only [const, sub_value, Expr.v_lit, Int.cast_sub, Int.cast_natCast] using!
    congrArg (fun a : ℤ => (a:ℝ)) (Int.toNat_sub_toNat_neg a)

theorem poly_value (t : Expr) (x y z : ℝ) (l : List ℤ) :
    (poly t l).value x y z = eval (t.value x y z) l := by
  induction l with
  | nil => simp only [poly, eval, Expr.v_lit, Nat.cast_zero]
  | cons a l ih => rw [poly, Expr.v_add, Expr.v_mul, const_value, ih, eval]

theorem eval_one (l : List ℤ) : eval 1 l = l.sum := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => simp [eval, ih]

def x : Expr := .var 0
def y : Expr := .var 1
def z : Expr := .var 2

def phases : ℕ → Expr × Expr :=
  Nat.rec (motive := fun _ => Expr × Expr) (.lit 1,z)
    (fun _ p => (p.2, (.lit 2 * z) * p.2 - ((.lit 1 - x*x)*(.lit 1 - y*y))*p.1))

def atPair (a : Expr) (u v : V) := a.value (u 0) (v 0) (planar u v)

theorem asPair (a : Expr) (u v : V) : a.value (u 0) (v 0) (planar u v) = atPair a u v := rfl
theorem at_X (u v : V) : atPair x u v = u 0 := by simp [atPair,x,Expr.v_var]
theorem at_Y (u v : V) : atPair y u v = v 0 := by simp [atPair,y,Expr.v_var]
theorem at_Z (u v : V) : atPair z u v = planar u v := by simp [atPair,z,Expr.v_var]

theorem at_dot (u v : V) : atPair (x*y+z) u v = ⟪u,v⟫ := by
  simp [atPair, Expr.v_add, Expr.v_mul, x,y,z,Expr.v_var, Packed.inner_xyz, planar, add_assoc]

theorem phases_value {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (m : ℕ) :
    atPair (phases m).1 u v = phase m u v ∧ atPair (phases m).2 u v = phase (m+1) u v := by
  induction m with
  | zero => exact ⟨by simp [phases,atPair,Expr.v_lit,phase_zero],(at_Z u v).trans (phase_one u v).symm⟩
  | succ m ih =>
    have eq : (phases (m+1)).2 = (.lit 2 * z) * (phases m).2 -
        ((.lit 1 - x*x)*(.lit 1 - y*y))*(phases m).1 := rfl
    exact ⟨ih.2, by
      simp only [eq, phase_rec_unit hu hv m, atPair, sub_value, Expr.v_mul, Expr.v_lit]
      simp only [asPair, at_X, at_Y, at_Z, ih.1, ih.2, Nat.cast_one, Nat.cast_ofNat, sq]⟩

abbrev Mode := ℕ × List ℤ

def expansion : List Mode → ℕ → Expr
  | [], _ => .lit 0
  | (a,l)::xs, m =>
    .lit a * poly x l * poly y l * (phases m).1 + expansion xs (m+1)

theorem expansion_pos {Y : Config} (hy : admissible Y) (ms : List Mode) (m : ℕ) :
    PosKernel (fun i j => atPair (expansion ms m) (Y i) (Y j)) := by
  induction ms generalizing m with
  | nil => simp [PosKernel, expansion, atPair, Expr.v_lit]
  | cons f fs ih =>
    exact (phase_psd Y m (fun t => eval t f.2) (Nat.cast_nonneg (α := ℝ) f.1)).add
      (ih (m+1)) |>.congr (by
        intro i j
        simp only [expansion, atPair, Expr.v_add, Expr.v_mul, Expr.v_lit, poly_value]
        simp only [asPair,at_X,at_Y,(phases_value (hy.2 i) (hy.2 j) m).1])

end T20.Rank.Zonal

