import T20.Chamber.MoveCoverage
import T20.Rank.MaskComplete
namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Controls from_controls)
open T20.Rank (realFactor g fee unround)
open Finset CaseGeometry Faces
noncomputable section

abbrev A := Fin 3
abbrev J := Fin 4
abbrev K := Fin 12
abbrev R := T20.Chamber.Move.Id

def graph (r : R) := graphId (fileFor r)
def pick (r : R) (f : Fin 36) (a : A) := eid (graph r) (corner36 f a)
def tip (r : R) (f : Fin 36) (a : A) := third (graph r) (corner36 f a)
def axis (k : K) : A := Fin.ofNat 3 (k.val/4)
def exponent (k : K) : J := Fin.ofNat 4 (k.val%4)
def prod (r : R) (Y : Config) (e : Edge) :=
  product Y (left (graph r) e) (right (graph r) e)

def transfer (r : R) (Y : Config) (e : Edge) :=
  ∑ j : J, ((matrixWord r (520+4*e.val+j.val):ℝ)/2^28) *
    FaceEdge.feature (Fin.ofNat 11 (7+j.val)) (prod r Y e) 1

def lam (r : R) (e : Edge) (j : J) : ℤ :=
  max 0 (matrixWord r (736+4*e.val+j.val))

def power (r : R) (Y : Config) (e : Edge) (j : J) :=
  ((0.778-prod r Y e)/(0.778-0.273608))^(2*j.val+1)

def dihedral (r : R) (Y : Config) (e : Edge) :=
  ∑ j : J, ((lam r e j:ℝ)/2^26)*power r Y e j

def theta (r : R) (Y : Config) (f : Fin 36) (a : A) :=
  2^24 * angleAt (graph r) Y (corner36 f a)
def chi (r : R) (Y : Config) (f : Fin 36) (k : K) :=
  2^24 * power r Y (pick r f (axis k)) (exponent k) * chiAt (graph r) Y (corner36 f (axis k))
def radial (r : R) (Y : Config) (f : Fin 36) (a : A) :=
  charge r Y (edgeRecord (graph r) (pick r f a))/2 +
  (if sign (graph r) (corner36 f a)=0 then -1 else 1)*transfer r Y (pick r f a)

theorem dihedral_nonnegative (r : R) {Y : Config} (hy : admissible Y)
    (hs : stationary Y) (hu : lowEnergy Y) (e : Edge) : 0 ≤ dihedral r Y e := by
  have lo := ((mask_ready (graph r)).2.1 e).1
  have high : prod r Y e < 0.778 := Separation.cap0778 hy hs hu _ _ lo.ne
  apply sum_nonneg
  intro j _
  have hn : 0 ≤ (lam r e j:ℝ) := by exact_mod_cast (show 0≤lam r e j from le_max_left ..)
  exact mul_nonneg (div_nonneg hn (by norm_num))
    (pow_nonneg (div_nonneg (sub_nonneg.mpr high.le) (by norm_num)) _)

theorem indexing (a : A) (j : J) :
    axis (finProdFinEquiv (a,j))=a ∧ exponent (finProdFinEquiv (a,j))=j := by
  revert a j
  decide +kernel

#print axioms dihedral_nonnegative
end
end T20.Chamber.Move.Tile

namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Controls from_controls)
open T20.Rank (realFactor g fee unround)
open Finset CaseGeometry Faces
noncomputable section

/-- Exact addresses of the angular and dihedral entries in a 952-word record. -/
structure Aligned (r : R) (f : Fin 36) (d : FaceCell.Data) : Prop where
  mu : ∀ a, d.mu a = matrixWord r (500+(tip r f a).val)
  lam : ∀ k, d.lam k = Tile.lam r (pick r f (axis k)) (exponent k)

theorem angle_terms {r : R} {f : Fin 36} {d : FaceCell.Data} (h : Aligned r f d) (Y : Config) :
    (∑ a,(d.mu a:ℝ)*theta r Y f a)/2^50 =
      ∑ a, anglePrice r (tip r f a) * angleAt (graph r) Y (corner36 f a) := by
  rw [sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [h.mu]
  unfold theta anglePrice
  ring

theorem dihedral_terms {r : R} {f : Fin 36} {d : FaceCell.Data} (h : Aligned r f d) (Y : Config) :
    (∑ k,(d.lam k:ℝ)*chi r Y f k)/2^50 =
      ∑ a, dihedral r Y (pick r f a) * chiAt (graph r) Y (corner36 f a) := by
  rw [← (finProdFinEquiv : A × J ≃ K).sum_comp (fun k => (d.lam k:ℝ)*chi r Y f k),
    Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div,dihedral,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [h.lam,chi,(indexing a j).1,(indexing a j).2]
  ring

theorem account {r : R} {f : Fin 36} {d : FaceCell.Data} (h : Aligned r f d) (Y : Config) :
    localPrice r Y (transfer r Y) (dihedral r Y) f =
      (∑ a,radial r Y f a) +
      ((∑ a,(d.mu a:ℝ)*theta r Y f a) - ∑ k,(d.lam k:ℝ)*chi r Y f k)/2^50 := by
  rw [sub_div,angle_terms h,dihedral_terms h]
  rw [←sum_sub_distrib,←sum_add_distrib]
  unfold localPrice
  refine sum_congr rfl fun a _ => ?_
  by_cases hs : sign (graphId (fileFor r)) (corner36 f a) = 0 <;>
    simp only [radial,tip,pick,graph,hs,↓reduceIte] <;> ring!

#print axioms account
end
end T20.Chamber.Move.Tile

namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Controls from_controls)
open T20.Rank (realFactor g fee unround)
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
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne ((mask_ready _).2.1 e).1.ne))

theorem length_sq (r : R) {Y : Config} (hy : admissible Y) (e : Edge) :
    length r Y e ^ 2 = 2-2*prod r Y e := by
  unfold length prod product
  rw [norm_sub_sq_real,hy.2,hy.2]
  ring

theorem primary_sum (r : R) {Y : Config} (hy : admissible Y) (e : Edge) :
    (∑ i : Fin 7, (primary r e i:ℝ) *
      (2^26 * FaceEdge.feature (Fin.castAdd 4 i) (prod r Y e) (length r Y e))) =
      2^25 * T20.Rank.Radial.price (primary r e) (prod r Y e) := by
  have chord : Dihedral.rad (prod r Y e) = (length r Y e)⁻¹ := by
    rw [Dihedral.rad,← length_sq r hy e,Real.sqrt_sq (length_pos r hy e).le]
  have f (i : Fin 6) : FaceEdge.feature (Fin.castAdd 4 i.succ) (prod r Y e) (length r Y e) =
      -Harmonic.leg (i.val+1) (prod r Y e) := by
    unfold FaceEdge.feature
    simp only [Fin.val_castAdd,Fin.val_succ, Nat.succ_ne_zero,if_false, if_pos (show i.val+1≤6 by omega)]
  rw [Fin.sum_univ_succ,T20.Rank.Radial.price,chord,mul_add,mul_sum]
  refine congrArg₂ (·+·) ?_ (sum_congr rfl fun i _ => ?_)
  · change _ * (2^26 * ((length r Y e)⁻¹/2)) = _
    ring
  · rw [f,T20.Rank.Radial.p_eval]
    ring

#print axioms labels
#print axioms primary_sum
end
end T20.Chamber.Move.Tile

namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Controls from_controls)
open T20.Rank (realFactor g fee unround)
open Finset CaseGeometry Faces
noncomputable section

theorem extra_sum (r : R) (Y : Config) (f : Fin 36) (a : A) :
    (∑ j : J, (shift r f a j:ℝ) * (2^26 *
      FaceEdge.feature (Fin.natAdd 7 j) (prod r Y (pick r f a)) (length r Y (pick r f a)))) =
    2^54 * ((if sign (graph r) (corner36 f a)=0 then -1 else 1)*transfer r Y (pick r f a)) := by
  rw [transfer,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have feature (t d : ℝ) (j : J) : FaceEdge.feature (Fin.natAdd 7 j) t d =
      FaceEdge.feature (Fin.ofNat 11 (7+j.val)) t 1 := by fin_cases j <;> rfl
  rw [feature,shift,Int.cast_mul]
  by_cases hs : sign (graph r) (corner36 f a) = 0 <;> simp [signed,hs] <;> ring!

theorem radial_estimate (r : R) {Y : Config} (hy : admissible Y) (f : Fin 36) (a : A) :
    (∑ l : Fin 11,(coefficients r f a l:ℝ) * (2^26 *
       FaceEdge.feature l (prod r Y (pick r f a)) (length r Y (pick r f a)))) - 6*2^26 ≤
    2^54 * radial r Y f a := by
  let e := pick r f a
  have loss : (2:ℝ)^26 * T20.Rank.Radial.price (primary r e) (prod r Y e)-12*2^26 ≤
      2^54 * charge r Y (edgeRecord (graph r) e) := by
    rw [charge,(labels (graph r) e).1,(labels (graph r) e).2]
    have h := unround Y hy (matrixFor r) (left (graph r) e) (right (graph r) e)
    dsimp only at h
    rw [Harmonic.dot3_inner] at h
    exact h
  unfold coefficients
  rw [Fin.sum_univ_add (a:=7) (b:=4)]
  simp only [Fin.append_left,Fin.append_right]
  rw [primary_sum r hy, extra_sum r Y f a, radial]
  dsimp only [e] at loss
  linarith only [loss]

theorem radial_bound (r : R) {Y : Config} (hy : admissible Y) (f : Fin 36) (a : A)
    {x : Knot} {U V : ℤ} (control : Controls x (coefficients r f a) U V)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (atBin : prod r Y (pick r f a)=(x.left:ℝ) +
      ((x.right:ℝ)-(x.left:ℝ))*s) :
    (1-s)*(U:ℝ)+s*(V:ℝ) ≤ 2^36 * radial r Y f a := by
  have upper := from_controls control (first_nonneg r f a) s _ _ hs.1 hs.2 atBin
    (length_pos r hy _) (length_sq r hy _)
  linarith only [upper.trans (radial_estimate r hy f a)]

#print axioms radial_bound
end
end T20.Chamber.Move.Tile
