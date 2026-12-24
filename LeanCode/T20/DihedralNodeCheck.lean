import T20.DihedralWords
import T20.DihedralFineCells
namespace T20.Dihedral
noncomputable section
def node16 (i j k : Fin 17) (a : Fin 3) (e : Fin 4) :=
  Support8.readI32 (FacePilot16.Data.node i) ((j.val*17+k.val)*16+4+4*a.val+e.val)

def nodePass (m i j k : Nat) (n : Nat) (raw : ℤ) : Bool :=
  let D := (1000000*m:ℤ)
  let x : ℤ := GridAngle.knotNum m i
  let y : ℤ := GridAngle.knotNum m j
  let z : ℤ := GridAngle.knotNum m k
  let A := 2^24*(D+x-y-z)*(778000*m-x)^n
  let B := raw*(504392*(m:ℤ))^n
  let G := (2*D-2*y)*(2*D-2*z)
  decide (0<2*D-2*y ∧ 0<2*D-2*z ∧
    (if 0≤A then 0≤B ∧ A*A ≤ B*B*G else 0≤B ∨ B*B*G≤A*A))

private theorem sqrt_sign {A B G : ℝ} (g : 0<G)
    (hc : if 0≤A then 0≤B ∧ A*A ≤ B*B*G else 0≤B ∨ B*B*G ≤ A*A) : A ≤ B*Real.sqrt G := by
  have sq : (B*Real.sqrt G)^2=B*B*G := by rw [mul_pow,Real.sq_sqrt g.le]; ring
  by_cases a : 0≤A
  · have h := (if_pos a).mp hc
    exact le_of_sq_le_sq (by rw [sq,pow_two]; exact h.2) (mul_nonneg h.1 (Real.sqrt_nonneg _))
  · rcases (if_neg a).mp hc with hb|hs
    · exact (le_of_not_ge a).trans (mul_nonneg hb (Real.sqrt_nonneg _))
    · by_cases hb : 0≤B
      · exact (le_of_not_ge a).trans (mul_nonneg hb (Real.sqrt_nonneg _))
      · have h := lt_of_not_ge a
        nlinarith only [sq,hs,h,lt_of_not_ge hb,g,Real.sqrt_pos.mpr g,mul_neg_of_neg_of_pos (lt_of_not_ge hb) (Real.sqrt_pos.mpr g)]

theorem nodePass_sound (m i j k n : Nat) (hm : 0 < m) (raw : ℤ) (ok : nodePass m i j k n raw = true) :
    2^24 * val n (FaceBinning.qk m i) (FaceBinning.qk m j) (FaceBinning.qk m k) ≤ (raw:ℝ) := by
  let D : ℤ := 1000000*m
  let x : ℤ := GridAngle.knotNum m i
  let y : ℤ := GridAngle.knotNum m j
  let z : ℤ := GridAngle.knotNum m k
  let A := 2^24*(D+x-y-z)*(778000*m-x)^n
  let C := (504392*(m:ℤ))^n
  let B := raw*C
  let G := (2*D-2*y)*(2*D-2*z)
  change decide (0<2*D-2*y ∧ 0<2*D-2*z ∧
    (if 0≤A then 0≤B ∧ A*A ≤ B*B*G else 0≤B ∨ B*B*G≤A*A)) = true at ok
  obtain ⟨py,pz,h⟩ := of_decide_eq_true ok
  have hy : (0:ℝ)<2*(D:ℝ)-2*(y:ℝ) := by exact_mod_cast py
  have hz : (0:ℝ)<2*(D:ℝ)-2*(z:ℝ) := by exact_mod_cast pz
  have gg : (0:ℝ)<G := by exact_mod_cast mul_pos py pz
  have key : (A:ℝ) ≤ (B:ℝ)*Real.sqrt (G:ℝ) := by
    apply sqrt_sign gg
    by_cases ha : 0≤A
    · rw [if_pos (show (0:ℝ) ≤ A by exact_mod_cast ha)]
      exact_mod_cast (if_pos ha).mp h
    · rw [if_neg (show ¬(0:ℝ) ≤ A by exact_mod_cast ha)]
      exact_mod_cast (if_neg ha).mp h
  have dp : 0 < (D:ℝ) := by dsimp [D]; positivity
  have cp : 0 < (504392:ℝ)*m := by positivity
  let V := 2-2*((y:ℝ)/D); let W := 2-2*((z:ℝ)/D)
  have vy : V*(D:ℝ) = 2*(D:ℝ)-2*(y:ℝ) := by dsimp [V]; field_simp
  have wz : W*(D:ℝ) = 2*(D:ℝ)-2*(z:ℝ) := by dsimp [W]; field_simp
  have vv : 0<V := by have g := vy.symm ▸ hy; exact pos_of_mul_pos_left g dp.le
  have ww : 0<W := by have g := wz.symm ▸ hz; exact pos_of_mul_pos_left g dp.le
  have root : Real.sqrt (G:ℝ) = (D:ℝ)*(Real.sqrt V * Real.sqrt W) := by
    have id : (G:ℝ)=(D:ℝ)^2*(V*W) := by dsimp [G]; push_cast; rw [← vy,← wz]; ring
    rw [id,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq dp.le,Real.sqrt_mul vv.le]
  have xn : ((FaceBinning.qk m i):ℝ) = (x:ℝ)/D := by dsimp [FaceBinning.qk,x,D]; push_cast; rfl
  have yn : ((FaceBinning.qk m j):ℝ) = (y:ℝ)/D := by dsimp [FaceBinning.qk,y,D]; push_cast; rfl
  have zn : ((FaceBinning.qk m k):ℝ) = (z:ℝ)/D := by dsimp [FaceBinning.qk,z,D]; push_cast; rfl
  have ze : zeta ((x:ℝ)/D) = (778000*(m:ℝ)-x)/(504392*(m:ℝ)) := by
    dsimp [zeta,step,D]; push_cast; field_simp; ring
  have le : lin ((x:ℝ)/D) ((y:ℝ)/D) ((z:ℝ)/D) = ((D:ℝ)+x-y-z)/D := by unfold lin; field_simp
  rw [root] at key
  unfold val
  rw [xn,yn,zn,ze,le,div_pow]
  change _ * (_ * _ * (Real.sqrt V)⁻¹ * (Real.sqrt W)⁻¹) ≤ _
  dsimp [A,B,C] at key; push_cast at key
  field_simp [dp.ne',cp.ne',(Real.sqrt_pos.mpr vv).ne',(Real.sqrt_pos.mpr ww).ne']
  rw [mul_comm (504392:ℝ) (m:ℝ)] at key
  nlinarith only [key]
end
end T20.Dihedral

namespace T20.Dihedral
noncomputable section
def verifyNode16 (i j k : Fin 17) : Prop := ∀ (a : Fin 3) (e : Fin 4),
  let p := rotated i j k a
  nodePass 4 p.1 p.2.1 p.2.2 (2*e.val+1) (node16 i j k a e) = true
noncomputable instance (i j k : Fin 17) : Decidable (verifyNode16 i j k) := by unfold verifyNode16; infer_instance

theorem fromNode16 (i j k : Fin 17) (h : verifyNode16 i j k) (a : Fin 3) (e : Fin 4) :
    2^24*rotatedVal a (2*e.val+1) (FaceBinning.qk 4 i) (FaceBinning.qk 4 j) (FaceBinning.qk 4 k) ≤ (node16 i j k a e:ℝ) := by
  have row := h a e
  let p := rotated i j k a
  have res := nodePass_sound 4 p.1 p.2.1 p.2.2 (2*e.val+1) (by decide) _ row
  fin_cases a <;> exact res
end
end T20.Dihedral
