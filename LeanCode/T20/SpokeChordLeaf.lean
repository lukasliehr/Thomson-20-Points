import T20.SpokeLinear
import T20.SpokeEndpoint
namespace T20.Bern.Spoke
open CAP CAP.Bernstein T20.Spoke
noncomputable section
/-- p and q encode a nonnegative multiplier of the negative determinant.
The angles have 22 fractional bits and the cosine interval has 40. -/
structure Line where
  p : ℕ
  q : ℕ
  lo : ℤ
  hi : ℤ
  a : ℕ
  b : ℕ

def credit (l : Line) : ℤ := (l.a:ℤ)*l.hi-l.b*l.lo
def mult (l : Line) : ℕ := 2^70*(l.hi-l.lo).toNat
def accepted (P : Params) (X Y Z μ : ℕ) (l : Line) : Bool :=
  decide (0<l.p ∧ l.lo<l.hi ∧ l.hi≤2^40 ∧ l.b≤l.a ∧ 0 ≤ credit l) &&
  endpointOK l.lo l.a && endpointOK l.hi l.b &&
  linearOK P X Y Z 0 0 1 (l.hi.toNat*2^40) ((-l.hi).toNat*2^40) &&
  linearOK P X Y Z l.p l.q 0 (l.p*μ*l.a*2^10) 0 &&
  linearOK P X Y Z (mult l*l.p) (mult l*l.q) (l.p*μ*(l.a-l.b)*2^40)
    (l.p*μ*(credit l).toNat*2^80) 0

private theorem cast_toNat {n : ℤ} (h : 0≤n) : (n.toNat:ℝ)=(n:ℝ) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg h]

private theorem interval_bound {u : ℤ} {z : ℝ}
    (h : (((-u).toNat*2^40:ℕ):ℝ) ≤ 0*z+1*(-z*2^80)+((u.toNat*2^40:ℕ):ℝ)) :
    z≤(u:ℝ)/2^40 := by
  have e : (u.toNat:ℝ)-((-u).toNat:ℝ)=(u:ℝ) := by
    exact_mod_cast (by omega : (u.toNat:ℤ)-((-u).toNat:ℤ)=u)
  push_cast at h
  linarith only [h,e]

private theorem scaled_line {l : Line} {μ : ℕ} {z x : ℝ} (left : l.lo < l.hi) (p : 0<l.p)
    (ab : l.b≤l.a) (nonneg : 0≤credit l)
    (h : (0:ℝ) ≤ ((mult l*l.p:ℕ):ℝ)*(x*2^80) +
      ((l.p*μ*(l.a-l.b)*2^40:ℕ):ℝ)*(-z*2^80) + ((l.p*μ*(credit l).toNat*2^80:ℕ):ℝ)) :
    0 ≤ ((l.hi:ℝ)/2^40-(l.lo:ℝ)/2^40)*x + ((μ:ℝ)/2^48) *
      ((l.a:ℝ)/2^22*((l.hi:ℝ)/2^40-z)+(l.b:ℝ)/2^22*(z-(l.lo:ℝ)/2^40)) := by
  have lp : (0:ℝ)<l.p := by exact_mod_cast p
  unfold mult at h
  push_cast [Nat.cast_sub ab] at h
  rw [cast_toNat (sub_nonneg.mpr left.le),cast_toNat nonneg] at h
  unfold credit at h
  push_cast at h
  apply nonneg_of_mul_nonneg_right (a:=(l.p:ℝ)) _ lp
  linarith only [h]

theorem accepted_sound {P : Params} {X Y Z μ : ℕ} {u v : ℕ → ℝ} {x y z : ℝ} {l : Line}
    (hp : Pre P) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i)
    (hx : Encloses P X u v (x*2^80)) (hy : Encloses P Y u v y) (hz : Encloses P Z u v (-z*2^80))
    (negative : y≤0) (ok : accepted P X Y Z μ l=true)
    {a b c : ℝ} (ha : Interval 0.2736 0.778 a) (hb : Interval 0.2736 0.778 b)
    (hc : Interval (-1) 0.778 c) (gram : Feasible a b c)
    (cos : z=GeometryC11Majorant.angleUpper a b c) :
    0 ≤ x+((μ:ℝ)/2^48)*CaseGeometry.angle c a b := by
  simp only [accepted,Bool.and_eq_true_iff,decide_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨pp,lt,top,ab,nn⟩,el⟩,er⟩,bound⟩,flat⟩,chord⟩ := ok
  have p : (0:ℝ)<l.p := by exact_mod_cast pp
  have left : (l.lo:ℝ)/2^40<(l.hi:ℝ)/2^40 := div_lt_div_of_pos_right (by exact_mod_cast lt) (by positivity)
  have right : (l.hi:ℝ)/2^40≤1 := (div_le_one (by positivity : (0:ℝ)<2^40)).mpr (by exact_mod_cast top)
  have read := eliminate_gram hp hu hv hx hy hz negative bound
  have hi : z≤(l.hi:ℝ)/2^40 := interval_bound (by simpa only [Nat.cast_zero,Nat.cast_one,zero_mul,zero_add] using read)
  apply chord_comparison ha hb hc gram (by positivity) left right (endpoint_sound el) (endpoint_sound er) (cos ▸ hi)
  · have floor := eliminate_gram hp hu hv hx hy hz negative flat
    push_cast at floor
    apply nonneg_of_mul_nonneg_right (a:=(l.p:ℝ)) _ p
    linarith only [floor]
  · rw [←cos]
    have t := eliminate_gram hp hu hv hx hy hz negative chord
    exact scaled_line lt pp ab nn (by simpa only [Nat.cast_zero] using t)
#print axioms accepted_sound
end
end T20.Bern.Spoke
