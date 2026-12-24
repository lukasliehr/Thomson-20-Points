import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
noncomputable section
namespace T20.GeometryDistance

def unit : ℚ := 10^10
def floorIndex (q : ℚ) := Int.toNat ⌊q*unit^2⌋
def root (q : ℚ) : ℚ := ((floorIndex q).sqrt : ℚ)/unit
def rootUp (q : ℚ) := root q + 1/unit

theorem root_enclosure {q : ℚ} (hq : 0 ≤ q) : 0 ≤ root q ∧ root q ^ 2 ≤ q ∧ q < rootUp q ^ 2 := by
  have hD : 0 < unit := by norm_num [unit]
  have hm : 0 ≤ q*unit^2 := mul_nonneg hq (sq_nonneg _)
  have he : ((floorIndex q : ℕ) : ℤ) = ⌊q*unit^2⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hm)
  have hlow : (floorIndex q : ℚ) ≤ q*unit^2 := by
    exact_mod_cast (he ▸ (Int.floor_le (α := ℚ) (q*unit^2)))
  have hupp : q*unit^2 < (floorIndex q : ℚ)+1 := by
    have e := Int.lt_floor_add_one (q*unit^2)
    rwa [← he,Int.cast_natCast] at e
  have hs : (((floorIndex q).sqrt:ℕ):ℚ)^2 ≤ (floorIndex q:ℚ) := by exact_mod_cast Nat.sqrt_le' _
  have ht : (floorIndex q:ℚ)+1 ≤ ((((floorIndex q).sqrt:ℕ):ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' _)
  unfold root rootUp
  refine ⟨div_nonneg (Nat.cast_nonneg _) hD.le,?_,?_⟩
  · rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hD)).mpr (hs.trans hlow)
  · change q < ((((floorIndex q).sqrt:ℕ):ℚ)/unit+1/unit)^2
    rw [← add_div,div_pow]
    exact (lt_div_iff₀ (sq_pos_of_pos hD)).mpr (hupp.trans_le ht)

def a (t m z : ℚ) : ℚ :=
  let d := m-t*z
  let v := (1-z^2)*(1-t^2)
  d/(if 0≤d then root v else rootUp v)

def c (z : ℚ) : ℚ :=
  let h : ℚ := 0.805
  if z ≤ h^2 then root ((h^2-z^2)/(1-z^2))
  else root (h^2*(1-z)/((1-h^2)*(1+z)))

def sumCos (u v : ℚ) : ℚ :=
  if 1 ≤ max u v then 1 else if min u v ≤ -1 ∨ u+v ≤ 0 then -1
  else u*v-root ((1-u^2)*(1-v^2))

def cell (t m : ℚ) (j : Fin 130) : Prop :=
  let x : ℚ := 0.765 + (0.778-0.765)*(j.val+1)/130
  let y : ℚ := 0.765 - (0.778-0.765)*j.val/130
  let v := a t m x
  let w := a t m y
  |v| < 1 ∧ |w| < 1 ∧ 0 < c x ∧ 0 < c y ∧
    sumCos v w < c x*c y - rootUp ((1-(c x)^2)*(1-(c y)^2))
instance (t m : ℚ) (j : Fin 130) : Decidable (cell t m j) := by unfold cell; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem step1 : ∀ i, cell (-0.428) (-0.04) i := by decide +kernel
theorem step2 : ∀ i, cell (-0.805) (-0.428) i := by decide +kernel

end T20.GeometryDistance
