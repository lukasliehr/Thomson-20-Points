import T20.GridAngle
import T20.GridSupport
import T20.CaseGeometry
namespace T20.FaceBinning
open Finset
noncomputable section
abbrev Level := Fin 4
def sub : Level → Nat := ![2,4,8,16]
def step : Level → Nat := ![8,4,2,1]
def qk (m i : Nat) : ℚ := (GridAngle.knotNum m i:ℚ)/(1000000*m)
def lower (l : Level) (i : Fin 64) := i.val/step l
def belongs (l : Level) (k : Nat) (t : ℝ) :=
  (qk (sub l) k:ℝ) ≤ t ∧ t ≤ (qk (sub l) (k+1):ℝ) ∧ (k+1 < 4*sub l → t < (qk (sub l) (k+1):ℝ))
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem grid_real (m i : Nat) : (qk m i : ℝ) = GridAngle.knot m i := by
  simp [qk,GridAngle.knot,GridAngle.vk,Numeric.Value.rat]
theorem grids : ∀ l : Level, ∀ i : Fin 64,
    lower l i < 4*sub l ∧ qk (sub l) (lower l i) ≤ qk 16 i.val ∧
    qk 16 (i.val+1) ≤ qk (sub l) (lower l i + 1) ∧
    qk (sub l) (lower l i) < qk (sub l) (lower l i+1) ∧
    (lower l i+1 < 4*sub l → i.val+1<64) ∧
    (lower l i < sub l ↔ i.val<16) ∧
    (lower l i)*step l ≤ i.val ∧ i.val < (lower l i+1)*step l := by decide +kernel

theorem refinements : ∀ l : Fin 3, ∀ i : Fin 64, lower l.succ i / 2 = lower l.castSucc i := by decide +kernel
theorem fine_order : ∀ i j : Fin 65, i<j → qk 16 i < qk 16 j := by decide +kernel

private def candidates (t : ℝ) := univ.filter fun i : Fin 64 => (qk 16 i:ℝ) ≤ t
private theorem inhabited (t : ℝ) (hl : 5921/20000 ≤ t) : (candidates t).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact le_trans (by norm_num [qk,GridAngle.knotNum,GridAngle.segmentEnd]) hl

def bin (t : ℝ) (hl : 5921/20000 ≤ t) : Fin 64 := (candidates t).max' (inhabited t hl)
theorem owned (t : ℝ) (hl : 5921/20000 ≤ t) (hu : t ≤ 389/500) :
    (qk 16 (bin t hl):ℝ) ≤ t ∧ t ≤ (qk 16 ((bin t hl).val+1):ℝ) ∧
    ((bin t hl).val+1 < 64 → t < (qk 16 ((bin t hl).val+1):ℝ)) := by
  let i := bin t hl
  have h0 := (mem_filter.mp (max'_mem (candidates t) (inhabited t hl))).2
  have hs (hs : i.val+1<64) : t < (qk 16 (i.val+1):ℝ) := by
    by_contra! ht
    let j : Fin 64 := ⟨i.val+1,hs⟩
    have hj : j ∈ candidates t := mem_filter.mpr ⟨mem_univ _,ht⟩
    have le : j ≤ i := le_max' _ _ hj
    exact Nat.not_succ_le_self i.val le
  refine ⟨h0,?_,hs⟩
  by_cases he : i.val+1<64
  · exact (hs he).le
  · have heq : i.val+1 = 64 := by have := i.isLt; omega
    change t ≤ (qk 16 (i.val+1):ℝ)
    rw [heq]
    exact le_trans hu (by norm_num [qk,GridAngle.knotNum,GridAngle.segmentEnd])

theorem all_levels (t : ℝ) (hl : 5921/20000 ≤ t) (hu : t ≤ 389/500) (l : Level) :
    belongs l (lower l (bin t hl)) t := by
  obtain ⟨h0,h1,hs⟩ := owned t hl hu
  obtain ⟨_,a,b,_,hh,_⟩ := grids l (bin t hl)
  exact ⟨(Rat.cast_le.mpr a).trans h0,h1.trans (Rat.cast_le.mpr b),fun hi => (hs (hh hi)).trans_le (Rat.cast_le.mpr b)⟩
end
end T20.FaceBinning
