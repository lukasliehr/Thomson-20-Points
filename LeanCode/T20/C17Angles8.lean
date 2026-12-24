import T20.RoutingInput
import T20.NumericBall
import CAP.Core.Packed
import CAP.Interval.SeriesSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
namespace T20.C17Angles8
open T20.Numeric
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
def nodeBytes : ℕ := fileSlice% "work/face64" 305988 46656
example : (fileSlice% "work/face64" 0 4 : ℕ) = 64 := by decide +kernel

def dataWord (i j k field : ℕ) : ℕ := CAP.slot 32 nodeBytes ((((i*9+j)*9+k)*16)+field)
private def edge : ℕ → ℕ | 0 => 273608 | 1 => 425000 | 2 => 560000 | 3 => 675000 | _ => 778000
private def knotNum (i : ℕ) := edge (i/2) + if i%2=1 then (edge (i/2+1)-edge (i/2))/2 else 0
def knot (i : ℕ) : ℝ := (knotNum i:ℝ)/1000000
private def vk (i : ℕ) : Value := Value.rat (knotNum i) 1000000
private def unitSq (x : Value) := (Value.nat 1).sub (x.mul x)
private def expr (i j k : ℕ) : Value :=
  ((vk i).sub ((vk j).mul (vk k))).mul (((unitSq (vk j)).mul (unitSq (vk k))).sqrt.inv)
def sphereCos (i j k : ℕ) : ℝ :=
  (knot i-knot j*knot k)/Real.sqrt ((1-knot j^2)*(1-knot k^2))
private theorem expr_real (i j k : ℕ) : (expr i j k).real = sphereCos i j k := by
  simp only [expr,vk,unitSq,sphereCos,knot,Value.rat,Value.nat,Value.sub,Value.mul,Value.sqrt,Value.inv,div_eq_mul_inv,sq] <;> norm_num
private def cosine (x : Value) : Value :=
  ⟨CAP.Interval.fcos precision offset 16 x.ball, Real.cos x.real, CAP.Interval.fcos_sound x.sound⟩
private abbrev S := 16777216
private def bound (n : ℕ) : Value := Value.rat n S
def nodeOK (i j k : ℕ) : Bool :=
  let n := dataWord i j k 0
  let c := expr i j k
  decide (n+1 < 3*S) && c.ltTest (cosine (bound n)) && (cosine (bound (n+1))).ltTest c &&
  decide (dataWord i j k 1 = dataWord j k i 0) && decide (dataWord i j k 2 = dataWord k i j 0)
private theorem accepted_of (i j k : Fin 9) (h : (List.range 9).all (fun j => (List.range 9).all (nodeOK i.val j)) = true) : nodeOK i.val j.val k.val = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)) k.val (List.mem_range.mpr k.isLt)

private theorem unpack (i j k : Fin 9) (ok : nodeOK i.val j.val k.val = true) :
    let n := dataWord i.val j.val k.val 0
    n+1 < 3*S ∧ (expr i.val j.val k.val).ltTest (cosine (bound n)) = true ∧
    (cosine (bound (n+1))).ltTest (expr i.val j.val k.val) = true ∧
    dataWord i.val j.val k.val 1 = dataWord j.val k.val i.val 0 ∧ dataWord i.val j.val k.val 2 = dataWord k.val i.val j.val 0 := by
  simpa only [nodeOK,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using ok
def AngleBound (n : ℕ) (theta : ℝ) : Prop := (n:ℝ)/S < theta ∧ theta < ((n:ℝ)+1)/S

theorem vertex (i j k : Fin 9) (ok : nodeOK i.val j.val k.val = true) :
    AngleBound (dataWord i.val j.val k.val 0) (Real.arccos (sphereCos i.val j.val k.val)) := by
  let n := dataWord i.val j.val k.val 0
  let c := sphereCos i.val j.val k.val
  let l : ℝ := n / (S:ℝ)
  let r : ℝ := ((n:ℝ)+1)/(S:ℝ)
  obtain ⟨hn,hl,hr,_,_⟩ := unpack i j k ok
  have hcosL : c < Real.cos l := by simpa only [c,l,n,expr_real,cosine,bound,Value.rat] using Value.lt_of_test _ _ hl
  have hcosR : Real.cos r < c := by simpa only [c,r,n,expr_real,cosine,bound,Value.rat,Nat.cast_add,Nat.cast_one] using Value.lt_of_test _ _ hr
  have hle : c≤1 := hcosL.le.trans (Real.cos_le_one _)
  have hge : -1≤c := (Real.neg_one_le_cos _).trans hcosR.le
  have hrn : (n:ℝ)+1 < 3*(S:ℝ) := by exact_mod_cast hn
  have hrπ : r ≤ Real.pi := le_trans (by dsimp [r]; apply (div_le_iff₀ (by norm_num : (0:ℝ)<S)).mpr; linarith only [hrn]) Real.pi_gt_three.le
  have hlr : l ≤ r := by dsimp [l,r]; apply div_le_div_of_nonneg_right <;> first | positivity | linarith
  change l < Real.arccos c ∧ Real.arccos c < r
  constructor
  · by_contra! hh
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg c) (hlr.trans hrπ) hh
    rw [Real.cos_arccos hge hle] at h
    exact h.not_gt hcosL
  · by_contra! hh
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤r by dsimp [r]; positivity) (Real.arccos_le_pi c) hh
    rw [Real.cos_arccos hge hle] at h
    exact h.not_gt hcosR
end
end T20.C17Angles8
