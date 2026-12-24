import T20.FaceDual
import Mathlib.Tactic
namespace T20.FaceCell
open Finset
open scoped BigOperators
abbrev Corner := FaceDual.Corners
abbrev Axis := Fin 3
abbrev Dihed := Fin 12
structure Data where
  line : Axis → Bool → ℤ
  mu : Axis → ℤ
  lam : Dihed → ℤ
  theta : Corner → Axis → ℤ
  cosine : Corner → Dihed → ℤ
  support : Corner → ℤ
  pos : Axis → ℤ
  neg : Axis → ℤ
  dihed : Dihed → ℤ
  supportErr : ℤ

def lineAt (d : Data) (i : Corner) : ℤ := ∑ j, d.line j (i.val.testBit j.val)
def charge (d : Data) (j : Axis) : ℤ := |d.mu j| * (if 0 < d.mu j then d.pos j else d.neg j)
def numerator (d : Data) (i : Corner) : ℤ := (∑ j,(d.mu j*d.theta i j-charge d j)) - ∑ k,d.lam k*(d.cosine i k+d.dihed k)
def g (d : Data) (i : Corner) := lineAt d i + numerator d i/16384
def r (d : Data) (i : Corner) := d.support i+d.supportErr
def check (d : Data) (bound : ℤ) := FaceDual.check bound (r d) (g d)
noncomputable def mean (w f : Corner → ℝ) := ∑ i,w i*f i
private theorem mean_sum {n : ℕ} (w : Corner → ℝ) (f : Fin n → Corner → ℝ) : mean w (fun i => ∑ j,f j i) = ∑ j,mean w (f j) := by
  simp only [mean,Finset.mul_sum]; exact Finset.sum_comm
private theorem mean_sub (w f a : Corner → ℝ) : mean w (fun i => f i-a i) = mean w f-mean w a := by simp only [mean,mul_sub,Finset.sum_sub_distrib]
private theorem mean_add (w f a : Corner → ℝ) : mean w (fun i => f i+a i) = mean w f+mean w a := by simp only [mean,mul_add,Finset.sum_add_distrib]
private theorem mean_scale (w f : Corner → ℝ) (a : ℝ) : mean w (fun i => a*f i) = a*mean w f := by
  unfold mean; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
private theorem mean_const (w : Corner → ℝ) (hw : ∑ i,w i=1) (a : ℝ) : mean w (fun _ => a) = a := by simp only [mean,← Finset.sum_mul,hw,one_mul]
private theorem mean_div (w f : Corner → ℝ) (a : ℝ) : mean w (fun i => f i/a) = mean w f/a := by
  unfold mean; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem signed (m l h : ℤ) (x t : ℝ) (lo : x-(l:ℝ) ≤ t) (hi : t ≤ x+(h:ℝ)) :
    (m:ℝ)*x-((|m| * (if 0 < m then l else h) : ℤ) : ℝ) ≤ (m:ℝ)*t := by
  by_cases hm : 0 < m
  · have hp : 0 ≤ (m:ℝ) := by exact_mod_cast hm.le
    simp only [if_pos hm,abs_of_pos hm,Int.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left lo hp]
  · have hz := le_of_not_gt hm
    have hn : (m:ℝ) ≤ 0 := by exact_mod_cast hz
    simp only [if_neg hm,abs_of_nonpos hz,Int.cast_mul,Int.cast_neg]
    nlinarith only [mul_le_mul_of_nonpos_left hi hn]

theorem numerator_mean (d : Data) (w : Corner → ℝ) (hw : ∑ i,w i=1) (θ : Axis → ℝ) (χ : Dihed → ℝ)
    (hl : ∀ j, mean w (fun i => (d.theta i j : ℝ))-(d.pos j:ℝ) ≤ θ j)
    (hh : ∀ j, θ j ≤ mean w (fun i => (d.theta i j : ℝ))+(d.neg j:ℝ))
    (hd : ∀ k, χ k ≤ mean w (fun i => (d.cosine i k : ℝ))+(d.dihed k:ℝ))
    (hp : ∀ k, 0 ≤ d.lam k) : mean w (fun i => (numerator d i:ℝ)) ≤ (∑ j,(d.mu j:ℝ)*θ j) - ∑ k,(d.lam k:ℝ)*χ k := by
  calc
    _ = (∑ j, ((d.mu j:ℝ)*mean w (fun i => (d.theta i j:ℝ))-(charge d j:ℝ))) - ∑ k, (d.lam k:ℝ)*(mean w (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ)) := by
      simp only [numerator,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_add,mean_sub,mean_sum,mean_scale,mean_add,mean_const w hw]
    _ ≤ _ := sub_le_sub (sum_le_sum fun j _ => signed _ _ _ _ _ (hl j) (hh j)) (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hd k) (by exact_mod_cast hp k))

theorem check_sound {d : Data} {bound : ℤ} (hc : check d bound = true) (w : Corner → ℝ) (hn : ∀ i,0 ≤ w i) (hw : ∑ i,w i=1)
    (supportOK : 0 ≤ mean w (fun i => (d.support i:ℝ))+(d.supportErr:ℝ))
    (θ : Axis → ℝ) (χ : Dihed → ℝ)
    (hl : ∀ j, mean w (fun i => (d.theta i j:ℝ))-(d.pos j:ℝ) ≤ θ j)
    (hh : ∀ j, θ j ≤ mean w (fun i => (d.theta i j:ℝ))+(d.neg j:ℝ))
    (hd : ∀ k, χ k ≤ mean w (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ))
    (hp : ∀ k,0 ≤ d.lam k) : (bound:ℝ) ≤ mean w (fun i => (lineAt d i:ℝ))+((∑ j,(d.mu j:ℝ)*θ j)-∑ k,(d.lam k:ℝ)*χ k)/16384 := by
  have hr : 0 ≤ mean w (fun i => (r d i:ℝ)) := by simpa only [r,Int.cast_add,mean_add,mean_const w hw] using supportOK
  have hmin : (bound:ℝ) ≤ mean w (fun i => (g d i:ℝ)) := FaceDual.check_sound hc w hn hw hr
  have floor (i : Corner) : (g d i:ℝ) ≤ (lineAt d i:ℝ)+(numerator d i:ℝ)/16384 := by
    have h : (numerator d i / 16384)*16384 ≤ numerator d i := Int.ediv_mul_le _ (by decide)
    have hh : ((numerator d i/16384 : ℤ):ℝ)*16384 ≤ (numerator d i:ℝ) := by exact_mod_cast h
    simp only [g,Int.cast_add]
    linarith only [hh]
  have hk := numerator_mean d w hw θ χ hl hh hd hp
  calc
    (bound:ℝ) ≤ mean w (fun i => (g d i:ℝ)) := hmin
    _ ≤ mean w (fun i => (lineAt d i:ℝ)+(numerator d i:ℝ)/16384) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (floor i) (hn i)
    _ = mean w (fun i => (lineAt d i:ℝ))+mean w (fun i => (numerator d i:ℝ))/16384 := by rw [mean_add,mean_div]
    _ ≤ _ := by linarith only [hk]
#print axioms check_sound
end T20.FaceCell
