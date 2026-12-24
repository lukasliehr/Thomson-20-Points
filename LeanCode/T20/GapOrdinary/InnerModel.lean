import T20.GapOrdinary.Perturb
import T20.GapOrdinary.Short

noncomputable section
namespace T20.GapOrdinary.Enclose
open T20.Crossing (R cheb cheb_val)
open T20.Crossing.Code (sigma sigma_val horner_val)
open T20.GapOrdinary.Radial (shortHorner short_eq)
open Gap

def base : ℕ := 2^102
theorem base_pos : 0 < base := by decide

def scaled (x : ℝ) := den x / (base:ℝ)
def denomR (v : R) := (shortHorner v denom).divide base
def numerR (v : R) := (shortHorner v numer).divide base
def pointR (v : R) := (R.nat 389 - R.nat 889 * v).divide 500
def argSmall (v : R) := R.nat 1 - R.nat 2 * v

theorem point_val (v : R) (x y z : ℝ) :
    (pointR v).val x y z = point (v.val x y z) := by
  simp only [pointR, R.val_div _ _ (by decide : 0 < 500), R.val_sub, R.val_mul, R.val_nat,
    Nat.cast_ofNat,point]

theorem arg_small (v : R) (x y z : ℝ) :
    (argSmall v).val x y z = arg ((pointR v).val x y z) := by
  rw [argSmall, R.val_sub, R.val_mul, R.val_nat, R.val_nat, Nat.cast_one, Nat.cast_ofNat, point_val]
  unfold point arg
  ring

theorem denom_val (v : R) (x y z : ℝ) :
    (denomR v).val x y z = scaled (v.val x y z) := by
  rw [denomR,R.val_div _ _ base_pos,short_eq,horner_val]
  rfl

theorem scaled_pos {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < scaled u :=
  div_pos (den_pos hu) (Nat.cast_pos.mpr base_pos)

theorem numer_val (v : R) (x y z : ℝ) (hv : v.val x y z ∈ Set.Icc (0:ℝ) 1) :
    (numerR v).val x y z = scaled (v.val x y z) * value (v.val x y z) := by
  rw [numerR,R.val_div _ _ base_pos,short_eq,horner_val]
  unfold scaled value num
  have h := den_pos hv
  have b : (0:ℝ) < base := Nat.cast_pos.mpr base_pos
  field_simp

def trimmed (w : Witness) (u : R) :=
  sigma 13 fun j =>
    if w.force.getD j.val 0 = 0 then R.nat 0 else s52 (w.force.getD j.val 0)*cheb u j.val

theorem trimmed_val (w : Witness) (u : R) (x y z : ℝ) :
    (trimmed w u).val x y z = (multR w u).val x y z := by
  simp only [trimmed,multR,sigma_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  case isTrue h => rw [h]; simp [R.val_mul,s52_val,R.val_nat]
  case isFalse => rfl

def work (w : Witness) (u v c : R) :=
  let a := pointR u
  let b := pointR v
  denomR v * core w a b c (argSmall u) (argSmall v) +
    trimmed w (argSmall u) * (numerR v * (c - a*b))

theorem work_val (w : Witness) (u v c : R) (x y z : ℝ)
    (hv : v.val x y z ∈ Set.Icc (0:ℝ) 1) :
    (work w u v c).val x y z =
      scaled (v.val x y z) *
       termAt w (point (u.val x y z)) (point (v.val x y z)) (c.val x y z) (value (v.val x y z)) := by
  simp only [work,R.val_add,R.val_mul,R.val_sub,denom_val, trimmed_val,numer_val _ _ _ _ hv,
    core_val w _ _ _ (arg_small u x y z) (arg_small v x y z), mult_val w (arg_small u x y z),
    point_val, termAt]
  ring

def unary (w : Witness) (u : R) :=
  let a := pointR u
  let q := work w u u (R.nat 1)
  (R.nat 2 - R.nat 2*a) * numerR u - (q+q) - R.nat 2 * denomR u * zonalR w a

theorem unary_val (w : Witness) (u : R) (x y z : ℝ) (hu : u.val x y z ∈ Set.Icc (0:ℝ) 1) :
    (unary w u).val x y z =
      scaled (u.val x y z) * pairAt w (point (u.val x y z)) (value (u.val x y z)) := by
  simp only [unary,R.val_add,R.val_mul,R.val_sub,R.val_nat,Nat.cast_one,Nat.cast_ofNat,
    work_val w u u (R.nat 1) x y z hu,numer_val _ _ _ _ hu,denom_val,zonal_val,point_val,pairAt]
  ring

#print axioms unary_val
end T20.GapOrdinary.Enclose
