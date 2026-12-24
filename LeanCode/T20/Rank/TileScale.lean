import T20.Rank.TileValues
namespace T20.Rank.Tile
open FaceBinning CaseGeometry
noncomputable section

abbrev Scale := Fin 5
def subdivisions : Scale → ℕ := ![2,4,8,16,32]
def stride : Scale → ℕ := ![16,8,4,2,1]
def subindex (l : Scale) (i : Fin 128) := i.val / stride l
def knot (l : Scale) (k : ℕ) : Knot :=
  if l=4 then .fine (Fin.ofNat 128 k)
  else .coarse (Fin.ofNat 120 (4*subdivisions l-8+k))

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem refinement : ∀ i : Fin 64,
    qk 32 (2*i.val)=qk 16 i.val ∧ qk 32 (2*i.val+2)=qk 16 (i.val+1) := by decide +kernel

theorem knots : ∀ l : Scale, ∀ i : Fin 128,
    let k := subindex l i
    let s := knot l k
    k < 4*subdivisions l ∧
    s.left = qk (subdivisions l) k ∧ s.right = qk (subdivisions l) (k+1) ∧
    s.left ≤ qk 32 i.val ∧ qk 32 (i.val+1) ≤ s.right ∧ s.left < s.right ∧
    (k < subdivisions l ↔ i.val/2<16) := by decide +kernel

def fine (t : ℝ) (i : Fin 64) : Fin 128 :=
  if t < (qk 32 (2*i.val+1):ℝ) then ⟨2*i.val,by omega⟩ else ⟨2*i.val+1,by omega⟩

theorem half (t : ℝ) (i : Fin 64) : (fine t i).val/2=i.val := by
  unfold fine;split <;> simp only <;> omega

theorem covered (t : ℝ) (hl : 5921/20000 ≤ t) (hu : t ≤ 389/500) :
    let i := fine t (bin t hl)
    (qk 32 i.val:ℝ) ≤ t ∧ t ≤ (qk 32 (i.val+1):ℝ) := by
  let b := bin t hl
  have h := owned t hl hu
  change (qk 32 (fine t b).val:ℝ) ≤ t ∧ t ≤ (qk 32 ((fine t b).val+1):ℝ)
  unfold fine;split
  · rename_i a
    exact ⟨by rw [(refinement b).1];exact h.1,a.le⟩
  · rename_i a
    exact ⟨le_of_not_gt a,by rw [(refinement b).2];exact h.2.1⟩

theorem interpolation {t : ℝ} {i : Fin 128} (lo : (qk 32 i.val:ℝ)≤t)
    (hi : t≤(qk 32 (i.val+1):ℝ)) (l : Scale) :
    let k := knot l (subindex l i)
    ∃ u ∈ Set.Icc (0:ℝ) 1, t=(k.left:ℝ)+((k.right:ℝ)-(k.left:ℝ))*u := by
  intro k
  obtain ⟨_,_,_,p,q,a,_⟩ := knots l i
  have h : (k.left:ℝ)<(k.right:ℝ) := Rat.cast_lt.mpr a
  have low : (k.left:ℝ)≤t := (Rat.cast_le.mpr p).trans lo
  have upp : t≤(k.right:ℝ) := hi.trans (Rat.cast_le.mpr q)
  have d := sub_pos.mpr h
  refine ⟨(t-k.left)/(k.right-k.left),⟨div_nonneg (sub_nonneg.mpr low) d.le,
    (div_le_one d).mpr (by linarith only [upp])⟩,?_⟩
  rw [mul_div_cancel₀ _ d.ne',add_sub_cancel]

#print axioms knots
#print axioms covered
#print axioms interpolation
end
end T20.Rank.Tile
