import T20.DihedralEnvelope
import T20.DihedralCells
import T20.DihedralScalar
namespace T20.Dihedral
open Scalar CertRange
noncomputable section

def bd (m : Nat) (s : Scalar.Axis) : Band :=
  ⟨⟨s.low/(D m:ℚ),s.high/(D m:ℚ)⟩,⟨0,s.radius/(Q:ℚ)⟩⟩
private theorem dpos {m : Nat} (hm : 0 < m) : 0 < (D m:ℝ) := by dsimp [D]; positivity
private theorem epos {m : Nat} (hm : 0 < m) : 0 < (E m:ℝ) := by dsimp [E]; positivity
private theorem bounds_eq (m i : Nat) :
    (bd m (axis m i)).x = (bin m i).x ∧ (bd m (axis m i)).f.hi = (bin m i).f.hi := by
  have ek (k) : Scalar.knot m k = GridAngle.knotNum m k := rfl
  simp only [bd,axis,ek,bin,D,Q,FaceBinning.qk,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_one,and_self]
private theorem cap_bound : ∀ l : FaceBinning.Level, ∀ i : Fin (4*FaceBinning.sub l),
    (bin (FaceBinning.sub l) i).x.hi ≤ 0.778 := by decide +kernel
private theorem max_div0 (x y : ℝ) (hy : 0 ≤ y) : max 0 (x/y) = (max 0 x)/y := by
  simpa using max_div_div_right hy 0 x
private theorem linear_bd (m : Nat) (hm : 0 < m) (x y z : Axis) : linLo (bd m x) (bd m y) (bd m z) = (lower m x y z:ℝ)/D m := by
  have hh := (dpos hm).ne'
  unfold linLo bd lower; push_cast; field_simp
private theorem zhi_bd (m : Nat) (hm : 0 < m) (x : Axis) :
    stepHi (bd m x) = ((H m:ℝ)-x.low)/(E m:ℝ) := by
  unfold stepHi bd zeta step H E D
  push_cast; field_simp; ring
private theorem zlo_bd (m : Nat) (hm : 0 < m) (x : Axis) :
    stepLo (bd m x) = ((H m:ℝ)-x.high)/(E m:ℝ) := by
  unfold stepLo bd zeta step H E D
  push_cast; field_simp; ring
private theorem step_ratio (m : Nat) (hm : 0 < m) : step=(D m:ℝ)/(E m:ℝ) := by
  unfold step D E; push_cast; field_simp; ring

private theorem eq_cross (m : Nat) (hm : 0 < m) (e : Fin 4) (x y z : Axis) :
    let n := 2*e.val+1
    crossCost n (bd m x) (bd m y) (bd m z) = (xnum m n x y z:ℝ)/((E m:ℝ)^n*(Q:ℝ)^2) := by
  let n := 2*e.val+1
  let L := lower m x y z
  let v : ℤ := H m-(if 0 ≤ L then x.high else x.low)
  have hz : (if 0 ≤ linLo (bd m x) (bd m y) (bd m z) then stepLo (bd m x) else stepHi (bd m x)) = (v:ℝ)/E m := by
    rw [linear_bd m hm,zhi_bd m hm,zlo_bd m hm]
    have h : 0 ≤ ((L:ℝ)/D m) ↔ 0≤L := by rw [le_div_iff₀ (dpos hm),zero_mul]; exact_mod_cast Iff.rfl
    change (if 0 ≤ ((L:ℝ)/D m) then _ else _) = _
    by_cases s : 0≤L <;> simp [v,s,h]
  let P : ℤ := D m*(2*n*(H m-x.low)^(n-1)-(n:ℤ)*(n-1:Nat)*v^(n-2)*L)
  have inner : 2*(n:ℝ)*step*(stepHi (bd m x))^(n-1) -
      (n:ℝ)*(n-1:Nat)*step^2*((v:ℝ)/E m)^(n-2)*linLo (bd m x) (bd m y) (bd m z) = (P:ℝ)/(E m:ℝ)^n := by
    rw [linear_bd m hm,zhi_bd _ hm,step_ratio m hm]
    dsimp only [P,L,n]
    have hE := (epos hm).ne'; have hD := (dpos hm).ne'
    fin_cases e <;> push_cast <;> norm_num <;> field_simp <;> ring
  change crossCost n _ _ _ = _
  unfold crossCost
  rw [hz]; dsimp only; rw [inner,max_div0 _ _ (pow_nonneg (epos hm).le n)]
  change _ = ((max 0 P*y.radius*z.radius:ℤ):ℝ)/_
  simp only [bd,Rat.cast_div,Rat.cast_intCast,Int.cast_mul,Int.cast_max,Int.cast_zero]
  ring

private theorem eq_side (m n : Nat) (hm : 0 < m) (x y z : Axis) :
    sideCost n (bd m x) (bd m y) (bd m z) = (ynum m n x y z:ℝ)/((E m:ℝ)^n*(D m:ℝ)*(Q:ℝ)^6) := by
  unfold sideCost
  rw [linear_bd m hm,zhi_bd _ hm]
  have low : 4*(1-((bd m y).x.lo:ℝ))-3*((lower m x y z:ℝ)/D m) = ((4*(D m-y.low)-3*lower m x y z:ℤ):ℝ)/D m := by
    dsimp [bd]; push_cast; have h := (dpos hm).ne'; field_simp
  rw [low,max_div0 _ _ (dpos hm).le]
  unfold ynum
  simp only [bd,Rat.cast_div,Rat.cast_intCast,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_max,Int.cast_zero,Int.cast_ofNat,div_pow]
  ring
def allowance (n : Nat) (u v w : Band) :=
  (2:ℝ)^21 * (((u.x.hi:ℝ)-u.x.lo)^2*crossCost n u v w+
    ((v.x.hi:ℝ)-v.x.lo)^2*sideCost n u v w+
    ((w.x.hi:ℝ)-w.x.lo)^2*sideCost n u w v)

private theorem width_bd (m : Nat) (s : Axis) : ((bd m s).x.hi:ℝ)-(bd m s).x.lo = (width s:ℝ)/(D m:ℝ) := by
  unfold width bd; push_cast; ring
theorem allow_bd (m : Nat) (hm : 0 < m) (e : Fin 4) (x y z : Axis) :
    allowance (2*e.val+1) (bd m x) (bd m y) (bd m z) =
    (numer m (2*e.val+1) x y z:ℝ)/(denom m (2*e.val+1):ℝ) := by
  unfold allowance numer denom
  rw [eq_cross m hm e,eq_side m _ hm,eq_side m _ hm,width_bd,width_bd,width_bd]
  push_cast
  have hp := (epos hm).ne'; have hd := (dpos hm).ne'; have hQ : (Q:ℝ)≠0 := by norm_num [Q]
  field_simp; ring

theorem scalar_cut (m : Nat) (hm : 0 < m) (i j k : Nat) (e : Fin 4) (loss : ℤ)
    (ok : Scalar.check m (2*e.val+1) (axis m i) (axis m j) (axis m k) loss = true) :
    allowance (2*e.val+1) (bin m i) (bin m j) (bin m k) ≤ (loss:ℝ) := by
  have exactNum : numer m (2*e.val+1) (axis m i) (axis m j) (axis m k) ≤ loss*denom m (2*e.val+1) := of_decide_eq_true ok
  have pos : (0:ℝ)<denom m (2*e.val+1) := by dsimp [denom,D,E,Q]; positivity
  have bound : (numer m (2*e.val+1) (axis m i) (axis m j) (axis m k):ℝ) ≤ (loss:ℝ)*(denom m (2*e.val+1):ℝ) := by exact_mod_cast exactNum
  have h := (allow_bd m hm e (axis m i) (axis m j) (axis m k)).trans_le ((div_le_iff₀ pos).mpr bound)
  let pack (b : Band) : Band := ⟨b.x,⟨0,b.f.hi⟩⟩
  have hb (j) : bd m (axis m j)=pack (bin m j) := by
    have q := bounds_eq m j
    change Band.mk _ (CertRange.R.mk 0 _) = Band.mk _ (CertRange.R.mk 0 _)
    exact congrArg₂ Band.mk q.1 (congrArg (CertRange.R.mk 0) q.2)
  rw [hb,hb,hb] at h
  exact h

theorem capOn (l : FaceBinning.Level) (i : Fin (4*FaceBinning.sub l)) :
    (bin (FaceBinning.sub l) i).x.hi ≤ 0.778 := cap_bound l i
#print axioms scalar_cut
end
end T20.Dihedral
