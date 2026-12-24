import T20.Dihedral128.Physical
namespace T20.Rank.Tile
open Dihedral FaceBinning
noncomputable section

theorem ends : ∀ i : Fin 128, (0.273608:ℚ) ≤ qk 32 i.val ∧
    qk 32 i.val ≤ qk 32 (i.val+1) ∧ qk 32 (i.val+1) ≤ 0.778 := by decide +kernel

theorem limits (i : Fin 128) {s : ℝ} (h : s ∈ Set.Icc (0:ℝ) 1) :
    gridAt 32 i s ∈ Set.Icc (0.273608:ℝ) 0.778 := by
  have l := (Rat.cast_le (K:=ℝ)).mpr (ends i).1
  have mid := (Rat.cast_le (K:=ℝ)).mpr (ends i).2.1
  have u := (Rat.cast_le (K:=ℝ)).mpr (ends i).2.2
  norm_num at l u
  unfold gridAt GridSupport.lerp
  constructor
  · linarith only [l,mul_nonneg h.1 (sub_nonneg.mpr mid)]
  · linarith only [u,mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr mid)]

private theorem rad_max {x : ℝ} (h : x ∈ Set.Icc (0.273608:ℝ) 0.778) :
    |rad x| ≤ 2 := by
  have lo : 1/2 ≤ Real.sqrt (2-2*x) := by
    apply Real.le_sqrt (by norm_num) (by linarith only [h.2]) |>.mpr
    linarith only [h.2]
  unfold rad
  rw [abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (inv_le_comm₀ (by linarith only [lo]) (by norm_num)).mpr (by linarith only [lo])

theorem bounded {x y z : ℝ} (a : x ∈ Set.Icc (0.273608:ℝ) 0.778)
    (b : y ∈ Set.Icc (0.273608:ℝ) 0.778) (c : z ∈ Set.Icc (0.273608:ℝ) 0.778)
    (n : ℕ) : val n x y z ≤ 8 := by
  have zz : |zeta x| ≤ 1 := by unfold zeta Dihedral.step; rw [abs_le]; constructor <;> linarith only [a.1,a.2]
  have ll : |lin x y z| ≤ 2 := by
    unfold lin; rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
  have zpow : |zeta x ^ n| ≤ 1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) zz
  have key := mul_le_mul zpow ll (abs_nonneg _) zero_le_one
  have pair := mul_le_mul key (rad_max b) (abs_nonneg _) (by norm_num)
  apply (le_abs_self _).trans
  rw [val,abs_mul,abs_mul,abs_mul]
  exact (mul_le_mul pair (rad_max c) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- An inactive cost channel is harmless. This explicit upper bound permits a
zero vertex table in that channel with no node certificates. -/
theorem inactive (i j k : Fin 128) {s t d : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (a : Fin 3) (n : ℕ) : 2^24*rotatedVal a n (gridAt 32 i s) (gridAt 32 j t) (gridAt 32 k d) ≤ 2^27 := by
  have x := limits i hs
  have y := limits j ht
  have z := limits k hd
  have hi : rotatedVal a n (gridAt 32 i s) (gridAt 32 j t) (gridAt 32 k d) ≤ 8 := by
    fin_cases a
    · exact bounded x y z n
    · exact bounded y z x n
    · exact bounded z x y n
  linarith only [hi]
#print axioms inactive
end
end T20.Rank.Tile
