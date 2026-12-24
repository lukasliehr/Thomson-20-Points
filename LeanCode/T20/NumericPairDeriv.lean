import T20.NumericRowDeriv
namespace T20.Numeric
private theorem gramDer (A B : ℝ → V3) (DA DB : V3) (a b t : ℝ)
    (hA : ∀ c, HasDerivAt (fun s => vcoord (A s) c) (vcoord DA c * a) t)
    (hB : ∀ c, HasDerivAt (fun s => vcoord (B s) c) (vcoord DB c * b) t) :
    HasDerivAt (fun s => (gram (A s) (B s)).real)
      ((gram DA (B t)).real*a + (gram (A t) DB).real*b) t := by
  apply (HasDerivAt.fun_add (HasDerivAt.fun_add ((hA 0).fun_mul (hB 0)) ((hA 1).fun_mul (hB 1))) ((hA 2).fun_mul (hB 2))).congr_deriv
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp [gram,vcoord,Value.mul,Value.add,h20,h21,h10] <;> ring

noncomputable def lineDt (p : Fin 3 → Value) (v : Fin 3 → ℝ) (i j : Fin 20) : ℝ :=
  (gram (drow p i false) (rows p j)).real*v (active i) +
  (gram (rows p i) (drow p j false)).real*v (active j)
noncomputable def lineDdt (p : Fin 3 → Value) (v : Fin 3 → ℝ) (i j : Fin 20) : ℝ :=
  (gram (drow p i true) (rows p j)).real*(v (active i))^2 +
  2*(gram (drow p i false) (drow p j false)).real*v (active i)*v (active j) +
  (gram (rows p i) (drow p j true)).real*(v (active j))^2

variable (P : ℝ → Fin 3 → Value) (v : Fin 3 → ℝ) (t : ℝ)
variable (hP : ∀ k, HasDerivAt (fun s => (P s k).real) (v k) t)
variable (hbox : ∀ k, 0 < 1-(P t k).real^2)

include hP hbox

theorem dotFirst (i j : Fin 20) : HasDerivAt (fun s => (gram (rows (P s) i) (rows (P s) j)).real)
    (lineDt (P t) v i j) t :=
  gramDer (fun s => rows (P s) i) (fun s => rows (P s) j) (drow (P t) i false) (drow (P t) j false) (v (active i)) (v (active j)) t (fun c => rowDerivAlong P i c t _ (hP _) (hbox _))
    (fun c => rowDerivAlong P j c t _ (hP _) (hbox _))

theorem dotSecond (i j : Fin 20) : HasDerivAt (fun s => lineDt (P s) v i j) (lineDdt (P t) v i j) t := by
  have a := gramDer (fun s => drow (P s) i false) (fun s => rows (P s) j) (drow (P t) i true) (drow (P t) j false) (v (active i)) (v (active j)) t (fun c => rowSecondAlong P i c t _ (hP _) (hbox _))
    (fun c => rowDerivAlong P j c t _ (hP _) (hbox _))
  have b := gramDer (fun s => rows (P s) i) (fun s => drow (P s) j false) (drow (P t) i false) (drow (P t) j true) (v (active i)) (v (active j)) t (fun c => rowDerivAlong P i c t _ (hP _) (hbox _))
    (fun c => rowSecondAlong P j c t _ (hP _) (hbox _))
  apply (HasDerivAt.fun_add (a.mul_const (v (active i))) (b.mul_const (v (active j)))).congr_deriv
  unfold lineDdt
  ring

noncomputable def lineFirst (p : Fin 3 → Value) (v : Fin 3 → ℝ) (i j : Fin 20) :=
  (charge p i j).real^3 * lineDt p v i j
noncomputable def lineSecond (p : Fin 3 → Value) (v : Fin 3 → ℝ) (i j : Fin 20) :=
  3*(charge p i j).real^5*(lineDt p v i j)^2 + (charge p i j).real^3 * lineDdt p v i j

variable (i j : Fin 20) (hsep : 0 < 2-2*(gram (rows (P t) i) (rows (P t) j)).real)
include hsep

theorem chargeFirst : HasDerivAt (fun s => (charge (P s) i j).real) (lineFirst (P t) v i j) t :=
  derivPair (dotFirst P v t hP hbox i j) hsep

theorem chargeSecond : HasDerivAt (fun s => lineFirst (P s) v i j) (lineSecond (P t) v i j) t := by
  apply (derivPairPartial (dotFirst P v t hP hbox i j) (dotSecond P v t hP hbox i j) hsep).congr_deriv
  change 3*(charge (P t) i j).real^5 * lineDt (P t) v i j * lineDt (P t) v i j + (charge (P t) i j).real^3 * lineDdt (P t) v i j = _
  unfold lineSecond
  ring
#print axioms chargeSecond
end T20.Numeric
