import T20.Chamber.LocalChecks
import T20.Chamber.Gram
import T20.Chamber.Squares

namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val circ circ_val)
open Finset CaseGeometry TerminalChebyshev
noncomputable section

abbrev T := Fin 1140
abbrev A := Fin 3
def u (t : T) := (Octa.coords t).1
def v (t : T) := (Octa.coords t).2.1
def w (t : T) := (Octa.coords t).2.2

theorem uv (t : T) : u t<v t := (Octa.triples_covered.1 t).1
theorem vw (t : T) : v t<w t := (Octa.triples_covered.1 t).2.1
theorem uw (t : T) : u t<w t := (uv t).trans (vw t)

def key (t : T) (a : A) := label (Octa.axisPair t a.val).1 (Octa.axisPair t a.val).2
def X (a : A) := R.onevar a
def U (W : Certificate) (t : T) (a : A) := Circuit.interval (W.single (key t a)) (X a)
def arg (W : Certificate) (Y : Config) (t : T) (a : A) := W.argument Y (key t a)
def value (W : Certificate) (Y : Config) (t : T) (r : R) :=
  r.val (arg W Y t 0) (arg W Y t 1) (arg W Y t 2)

variable (W : Certificate) (Y : Config) (t : T)

theorem xval (a : A) : value W Y t (X a) = arg W Y t a := by
  rw [value,X,R.val_var]
  fin_cases a <;> rfl

theorem argument {i j : Label} (ij : i<j) :
    W.argument Y (label i j) = Matrices.axis W Y i j := by
  rw [Matrices.axis,min_eq_left ij.le,max_eq_right ij.le]

theorem argument_flip (i j : Label) : Matrices.axis W Y i j = Matrices.axis W Y j i := by
  rw [Matrices.axis,Matrices.axis,min_comm i j,max_comm i j]

theorem uval (a : A) : value W Y t (U W t a) = raw Y (key t a) := by
  have e := Circuit.interval_val (W.single (key t a)) (raw Y (key t a))
  simp only [Circuit.interval,R.val_add,R.val_mul,Circuit.frac_val,R.val_var,Matrix.cons_val_zero] at e
  rw [U,value,Circuit.interval,R.val_add,R.val_mul,Circuit.frac_val,Circuit.frac_val]
  rw [show (X a).val (arg W Y t 0) (arg W Y t 1) (arg W Y t 2) = arg W Y t a from xval W Y t a]
  exact e

theorem t0 : value W Y t (U W t 0) = product Y (u t) (v t) := by
  rw [uval]
  change raw Y (label (u t) (v t)) = _
  rw [raw,consistent _ _ (uv t)]

theorem t1 : value W Y t (U W t 1) = product Y (u t) (w t) := by
  rw [uval]
  change raw Y (label (u t) (w t)) = _
  rw [raw,consistent _ _ (uw t)]

theorem t2 : value W Y t (U W t 2) = product Y (v t) (w t) := by
  rw [uval]
  change raw Y (label (v t) (w t)) = _
  rw [raw,consistent _ _ (vw t)]

#print axioms t2
end
end T20.Chamber.Price.Tri
