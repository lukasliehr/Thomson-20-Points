import T20.Rank.TileControls
namespace T20.Rank.Tile
open Finset CaseGeometry Faces
open T20.FaceLeaf0 (firstV secondV)
noncomputable section

def primary (r : R) (e : Edge) : Fin 7 → ℤ :=
  Rank.g (matrixFor r) (left (graph r) e) (right (graph r) e)
def signed (r : R) (f : Fin 36) (a : A) : ℤ :=
  if sign (graph r) (corner36 f a)=0 then -1 else 1
def shift (r : R) (f : Fin 36) (a : A) (j : J) :=
  signed r f a * matrixWord r (520+4*(pick r f a).val+j.val)
def coefficients (r : R) (f : Fin 36) (a : A) : Fin 11 → ℤ :=
  Fin.append (primary r (pick r f a)) (shift r f a)

theorem first_nonneg (r : R) (f : Fin 36) (a : A) : 0 ≤ coefficients r f a 0 := by
  have eq := Fin.append_left (primary r (pick r f a)) (shift r f a) 0
  change coefficients r f a 0 = primary r (pick r f a) 0 at eq
  rw [eq,primary,Rank.g,Fin.cases_zero]
  decide

theorem labels : ∀ (g : Fin 2) (e : Edge), firstV (edgeRecord g e) = left g e ∧
    secondV (edgeRecord g e) = right g e := by decide +kernel

def length (r : R) (Y : Config) (e : Edge) :=
  ‖Y (left (graph r) e)-Y (right (graph r) e)‖

theorem length_pos (r : R) {Y : Config} (hy : admissible Y) (e : Edge) :
    0 < length r Y e := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne ((mask_ready _).2.2.2.1 e).1.ne))

theorem length_sq (r : R) {Y : Config} (hy : admissible Y) (e : Edge) :
    length r Y e ^ 2 = 2-2*prod r Y e := by
  unfold length prod product
  rw [norm_sub_sq_real,hy.2,hy.2]
  ring

theorem primary_sum (r : R) {Y : Config} (hy : admissible Y) (e : Edge) :
    (∑ i : Fin 7, (primary r e i:ℝ) *
      (2^26 * FaceEdge.feature (Fin.castAdd 4 i) (prod r Y e) (length r Y e))) =
      2^25 * Radial.price (primary r e) (prod r Y e) := by
  have chord : Dihedral.rad (prod r Y e) = (length r Y e)⁻¹ := by
    rw [Dihedral.rad,← length_sq r hy e,Real.sqrt_sq (length_pos r hy e).le]
  have f (i : Fin 6) : FaceEdge.feature (Fin.castAdd 4 i.succ) (prod r Y e) (length r Y e) =
      -Harmonic.leg (i.val+1) (prod r Y e) := by
    unfold FaceEdge.feature
    simp only [Fin.val_castAdd,Fin.val_succ, Nat.succ_ne_zero,if_false, if_pos (show i.val+1≤6 by omega)]
  rw [Fin.sum_univ_succ,Radial.price,chord,mul_add,mul_sum]
  refine congrArg₂ (·+·) ?_ (sum_congr rfl fun i _ => ?_)
  · change _ * (2^26 * ((length r Y e)⁻¹/2)) = _
    ring
  · rw [f,Radial.p_eval]
    ring

#print axioms labels
#print axioms primary_sum
end
end T20.Rank.Tile
