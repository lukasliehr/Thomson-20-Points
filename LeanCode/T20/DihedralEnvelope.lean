import T20.DihedralRanges
namespace T20.Dihedral
noncomputable section
open Interpolation AngleCells CertRange
def stepLo (b : Band) : ℝ := zeta b.x.hi
def stepHi (b : Band) : ℝ := zeta b.x.lo
def linLo (u v w : Band) : ℝ := 1+u.x.lo-v.x.hi-w.x.hi
def crossCost (n : Nat) (u v w : Band) : ℝ :=
  let z := if 0≤linLo u v w then stepLo u else stepHi u
  max 0 (2*(n:ℝ)*step*(stepHi u)^(n-1) -
    (n:ℝ)*(n-1:Nat)*step^2*z^(n-2)*linLo u v w) * (v.f.hi:ℝ) * (w.f.hi:ℝ)
def sideCost (n : Nat) (u v w : Band) : ℝ :=
  (stepHi u)^n * max 0 (4*(1-(v.x.lo:ℝ))-3*linLo u v w)*(v.f.hi:ℝ)^5*(w.f.hi:ℝ)

private theorem zr {u : Band} {x : ℝ} (xu : u.x.Holds x) (cap : u.x.hi ≤ 0.778) :
    0 ≤ stepLo u ∧ stepLo u ≤ zeta x ∧ zeta x ≤ stepHi u := by
  have hi : (u.x.hi:ℝ) ≤ 0.778 := by
    have q := (Rat.cast_le (K:=ℝ)).2 cap
    norm_num at q ⊢; exact q
  have s : 0 ≤ step := by norm_num [step]
  unfold stepLo stepHi zeta; exact ⟨mul_nonneg (sub_nonneg.mpr hi) s,
    mul_le_mul_of_nonneg_right (by linarith [xu.2]) s,mul_le_mul_of_nonneg_right (by linarith [xu.1]) s⟩
private theorem lowerlin {u v w : Band} {x y z : ℝ} (hx : u.x.Holds x) (hy : v.x.Holds y) (hz : w.x.Holds z) :
    linLo u v w ≤ lin x y z := by unfold lin linLo; linarith only [hx.1,hy.2,hz.2]

theorem cross_bound (n : Nat) {u v w : Band} {x y z : ℝ} (uCap : u.x.hi≤0.778) (vGood : v.Good) (wGood : w.Good)
    (hx : u.x.Holds x) (hy : v.x.Holds y) (hz : w.x.Holds z) : -(crossCost n u v w) ≤ x2 n x y z := by
  obtain ⟨lo,l,h⟩ := zr hx uCap
  have s : 0 ≤ step := by norm_num [step]
  have zp := lo.trans l
  have ry : 0 ≤ rad y := by unfold rad; positivity
  have rz : 0 ≤ rad z := by unfold rad; positivity
  have cy := (band_sound vGood hy).2; have cz := (band_sound wGood hz).2
  have powhi := pow_le_pow_left₀ zp h (n-1)
  have low := lowerlin hx hy hz
  let mn := linLo u v w
  let chosen := if 0 ≤ mn then stepLo u else stepHi u
  have lh : chosen^(n-2)*mn ≤ zeta x^(n-2)*lin x y z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left low (pow_nonneg zp _))
    by_cases sign : 0 ≤ mn
    · simp only [chosen,if_pos sign]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo l _) sign
    · simp only [chosen,if_neg sign]; exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ zp h _) (le_of_not_ge sign)
  let C := (n:ℝ)*((n-1:Nat):ℝ)*step^2
  let A := 2*(n:ℝ)*step*(stepHi u)^(n-1) - C*chosen^(n-2)*mn
  have first := mul_le_mul_of_nonneg_left lh (show 0≤C by dsimp [C]; positivity)
  have last := mul_le_mul_of_nonneg_left powhi (show 0≤2*(n:ℝ)*step by positivity)
  have mid : 2*(n:ℝ)*step*zeta x^(n-1) - C*zeta x^(n-2)*lin x y z ≤ max 0 A :=
    le_trans (by dsimp [A]; linarith only [first,last]) (le_max_right _ _)
  have h1 := mul_le_mul mid cy ry (le_max_left _ _)
  have h2 := mul_le_mul h1 cz rz (mul_nonneg (le_max_left _ _) (ry.trans cy))
  change -(max 0 A * (v.f.hi:ℝ)*(w.f.hi:ℝ)) ≤ _
  unfold x2; dsimp only [C] at h2; linarith only [h2]

theorem side_bound (n : Nat) {u v w : Band} {x y z : ℝ} (uCap : u.x.hi≤0.778) (vGood : v.Good) (wGood : w.Good)
    (hx : u.x.Holds x) (hy : v.x.Holds y) (hz : w.x.Holds z) : -(sideCost n u v w) ≤ y2 n x y z := by
  obtain ⟨lo,l,h⟩ := zr hx uCap
  have zp := lo.trans l
  have ry : 0≤rad y := by unfold rad; positivity
  have rz : 0≤rad z := by unfold rad; positivity
  have cy := (band_sound vGood hy).2; have cz := (band_sound wGood hz).2
  let A := max 0 (4*(1-(v.x.lo:ℝ))-3*linLo u v w)
  have mid : 4*(1-y)-3*lin x y z ≤ A := le_trans (by linarith only [hy.1,lowerlin hx hy hz]) (le_max_right _ _)
  have s1 := mul_le_mul mid (pow_le_pow_left₀ zp h n) (pow_nonneg zp _) (le_max_left _ _)
  have s2 := mul_le_mul s1 (pow_le_pow_left₀ ry cy 5) (pow_nonneg ry _) (mul_nonneg (le_max_left _ _) (pow_nonneg (zp.trans h) _))
  have s3 := mul_le_mul s2 cz rz (mul_nonneg (mul_nonneg (le_max_left _ _) (pow_nonneg (zp.trans h) _)) (pow_nonneg (ry.trans cy) _))
  change -((stepHi u)^n*A*(v.f.hi:ℝ)^5*(w.f.hi:ℝ)) ≤ _
  unfold y2; linarith only [s3]
#print axioms side_bound
end
end T20.Dihedral
