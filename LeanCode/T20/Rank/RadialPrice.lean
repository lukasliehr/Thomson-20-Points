import T20.Rank.RadialCurve
import T20.PairFloor
namespace T20.Rank.Radial
open Finset
noncomputable section
def idx (i : Fin 5933) : Fin 47 := ⟨i.val/128,by omega⟩
def point (i : Fin 5933) : ℝ := ((i.val:ℝ)-4096)/4096
def sample (i : Fin 5933) (l : Fin 7) := word (idx i) (i.val%128) l.val
def feature (x : ℝ) : Fin 7 → ℝ := Fin.cases (Dihedral.rad x) (fun l => -2*(p l).eval x)
def paidRow (g : Fin 7 → ℤ) (i : Fin 5933) := (∑ l,g l*sample i l)+(∑ l,min 0 (g l))

theorem floor_at (i : Fin 5933) (h : slab (idx i) (min 128 (5933-128*(idx i).val))=true) (l : Fin 7) :
    (sample i l:ℝ) ≤ 2^26*feature (point i) l ∧ 2^26*feature (point i) l < (sample i l:ℝ)+1 := by
  change CAP.Enum.allBelow _ _=true at h
  have m : i.val%128 < min 128 (5933-128*(idx i).val) := by dsimp [idx]; omega
  have good := (CAP.Enum.allBelow_iff _ _).mp h _ m
  have eq : 128*(idx i).val+i.val%128=i.val := Nat.div_add_mod _ _
  change rowOK (((128*(idx i).val+i.val%128:Nat):ℤ)-D) _ (i.val%128)=true at good
  rw [eq] at good
  have v := floor_model _ _ _ good
  have pt : (((i.val:ℤ)-D:ℤ):ℝ)/D=point i := by unfold point D; push_cast; rfl
  dsimp only at v; rw [pt] at v
  induction l using Fin.cases with
  | zero => exact v.1
  | succ k =>
    have h := v.2 k
    rw [← p_eval] at h
    change (word (idx i) (i.val%128) k.succ:ℝ) ≤ (2:ℝ)^26*(-2*(p k).eval (point i)) ∧
      (2:ℝ)^26*(-2*(p k).eval (point i)) < (word (idx i) (i.val%128) k.succ:ℝ)+1
    constructor <;> linarith only [h.1,h.2]

theorem endpoint_price (g : Fin 7 → ℤ) (i : Fin 5933)
    (h : ∀ l, (sample i l:ℝ) ≤ 2^26*feature (point i) l ∧ 2^26*feature (point i) l < (sample i l:ℝ)+1) :
    (paidRow g i:ℝ) ≤ 2^26*price g (point i) := by
  have lo := sum_le_sum (s:=univ) fun l _ => PairFloor.signedLower (g l) _ _ (h l).1 (h l).2.le
  simp only [paidRow,Int.cast_add,Int.cast_sum,Int.cast_mul]
  rw [← sum_add_distrib]
  apply lo.trans
  rw [Fin.sum_univ_succ]
  simp only [feature,Fin.cases_zero,Fin.cases_succ,price,mul_add,mul_sum]
  apply le_of_eq; congr 1
  · ring
  · exact sum_congr rfl fun l _ => by ring

theorem between_prices (g : Fin 7 → ℤ) (g0 : 0≤g 0) (i j : Fin 5933) (succ : i.val+1=j.val)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (fee : ℤ)
    (left : fee+(rate g+1)/2 ≤ paidRow g i) (right : fee+(rate g+1)/2 ≤ paidRow g j)
    (floors : ∀ k, (paidRow g k:ℝ) ≤ 2^26*price g (point k)) :
    (fee:ℝ) ≤ 2^26*price g (GridSupport.lerp s (point i) (point j)) := by
  have ceil : rate g ≤ ((rate g+1)/2)*2 := by omega
  have ceilR : (rate g:ℝ) ≤ (((rate g+1)/2:ℤ):ℝ)*2 := by exact_mod_cast ceil
  have lo : (fee:ℝ)+(((rate g+1)/2:ℤ):ℝ) ≤ (paidRow g i:ℝ) := by exact_mod_cast left
  have hi : (fee:ℝ)+(((rate g+1)/2:ℤ):ℝ) ≤ (paidRow g j:ℝ) := by exact_mod_cast right
  have minimum (k : Fin 5933) : -1≤point k ∧ point k≤1/2 := by
    have h0 : 0 ≤ (k.val:ℝ) := by positivity
    have h1 : (k.val:ℝ)<5933 := by exact_mod_cast k.isLt
    unfold point; constructor <;> linarith
  have inc : point j=point i+1/4096 := by
    have h : (i.val:ℝ)+1=j.val := by exact_mod_cast succ
    unfold point; linarith
  have curve := segment_loss g g0 (minimum i).1 (minimum j).2 inc hs
  have l := lo.trans (floors i); have r := hi.trans (floors j)
  have a := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hs.2)
  have b := mul_le_mul_of_nonneg_left r hs.1
  unfold GridSupport.lerp at curve ⊢
  linarith only [a,b,curve,ceilR]

#print axioms between_prices
end
end T20.Rank.Radial
