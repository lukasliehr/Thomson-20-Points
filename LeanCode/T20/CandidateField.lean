import T20.CandidateActions
import T20.Stationary
import T20.Candidate
namespace T20
noncomputable section
open Finset
private theorem row_ip (x y : V) : inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
private theorem eq_zero_xyz (w : V) (hx : w 0=0) (hy : w 1=0) (hz : w 2=0) : w=0 := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem field_reaches : ∀ i : Fin 20, ∃ (k : SymKey) (a : Fin 20),
    (a=4 ∨ a=9 ∨ a=10 ∨ a=15) ∧ Action.perm k a=i := by decide +kernel

theorem equivariant_field_zero (p : Fin 3 → ℝ) (hb : CandidateBox p) (W : Fin 20 → V)
    (equ : ∀ k i, symMap k (W i) = W (Action.perm k i))
    (tan : ∀ i, inner ℝ (conf p i) (W i) = 0)
    (w9 : W 9 2=0) (w10 : W 10 2=0) (w15 : W 15 0=0) : ∀ i, W i=0 := by
  let vert : SymKey := (0,true,false)
  let hor : SymKey := (0,false,true)
  let rot : SymKey := (1,false,false)
  have mirror (i : Fin 20) (h : Action.perm vert i=i) : W i 1=0 := by
    have e := equ vert i
    rw [h] at e
    have ey := congrArg (fun v : V => v 1) e
    change 0*W i 0+1*((-1)*W i 1)=W i 1 at ey
    linarith
  have wy4 := mirror 4 (by decide +kernel)
  have wy9 := mirror 9 (by decide +kernel)
  have wy10 := mirror 10 (by decide +kernel)
  have ez15 := equ hor 15
  rw [show Action.perm hor 15=15 by decide +kernel] at ez15
  have ez := congrArg (fun w : V => w 2) ez15
  change (-1)*W 15 2 = W 15 2 at ez
  have wz15 : W 15 2=0 := by linarith
  have er := equ rot 4
  rw [show Action.perm rot 4=4 by decide +kernel] at er
  have ex := congrArg (fun w : V => w 0) er
  change (-1/2:ℝ)*W 4 0-(Real.sqrt 3/2)*(1*W 4 1)=W 4 0 at ex
  rw [wy4] at ex
  have wx4 : W 4 0=0 := by linarith
  have z4 := tan 4
  rw [row_ip] at z4
  change 0*W 4 0+0*W 4 1+1*W 4 2=0 at z4
  have zero4 := eq_zero_xyz _ wx4 wy4 (by linarith : W 4 2=0)
  have rad (z : ℝ) (h : -1<z ∧ z<1) : Real.sqrt (1-z^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0<1+z by linarith [h.1])])).ne'
  have ha := hb.1
  have hh := hb.2.1
  have hc := hb.2.2
  change _ ≤ _ ∧ _ ≤ _ at ha hh hc
  have a0 := rad (p 0) (by constructor <;> linarith [ha.1,ha.2])
  have b0 := rad (p 1) (by constructor <;> linarith [hh.1,hh.2])
  have c0 := rad (p 2) (by constructor <;> linarith [hc.1,hc.2])
  have x9 : conf p 9 0 = Real.sqrt (1-(p 1)^2) := by
    change 1*Real.sqrt (1-(p 1)^2)-0*0= _
    ring
  have x10 : conf p 10 0 = -Real.sqrt (1-(p 0)^2) := by
    let r := Real.sqrt (1-(p 0)^2)
    change (-1/2:ℝ)*(r/2)-(Real.sqrt 3/2)*(Real.sqrt 3*r/2) = -r
    linear_combination (-r/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have y15 : conf p 15 1 = Real.sqrt (1-(p 2)^2) := by
    change 0*p 2+1*(1*Real.sqrt (1-(p 2)^2))= _
    ring
  have b := tan 9
  rw [row_ip,wy9,w9,x9] at b
  have wx9 : W 9 0=0 := (mul_eq_zero.mp (by simpa using b)).resolve_left b0
  have a := tan 10
  rw [row_ip,wy10,w10,x10] at a
  have wx10 : W 10 0=0 := (mul_eq_zero.mp (by simpa only [mul_zero,add_zero] using a)).resolve_left (neg_ne_zero.mpr a0)
  have c := tan 15
  rw [row_ip,w15,wz15,y15] at c
  have wy15 : W 15 1=0 := (mul_eq_zero.mp (by simpa using c)).resolve_left c0
  have zero9 := eq_zero_xyz _ wx9 wy9 w9
  have zero10 := eq_zero_xyz _ wx10 wy10 w10
  have zero15 := eq_zero_xyz _ w15 wy15 wz15
  intro i
  obtain ⟨k,a,hg,ea⟩ := field_reaches i
  rw [← ea, ← equ k a]
  have hzero : W a=0 := by rcases hg with rfl|rfl|rfl|rfl <;> assumption
  rw [hzero,map_zero]
end
end T20
