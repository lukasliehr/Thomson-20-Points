import T20.DihedralDeriv
import T20.AngleAxes
namespace T20.Dihedral
noncomputable section
open CertRange AngleCells Interpolation

structure Band where
  x : R
  f : R
def Band.Good (b : Band) : Prop :=
  b.x.lo ≤ b.x.hi ∧ b.x.hi < 1 ∧ 0≤b.f.lo ∧ 0≤b.f.hi ∧
    b.f.lo^2*(2-2*b.x.lo) ≤ 1 ∧ 1≤b.f.hi^2*(2-2*b.x.hi)
instance (b : Band) : Decidable b.Good := by unfold Band.Good; infer_instance

theorem band_sound {b : Band} (h : b.Good) {v : ℝ} (hv : b.x.Holds v) : b.f.Holds (rad v) := by
  have hi : (b.x.hi:ℝ)<1 := by exact_mod_cast h.2.1
  have pos : 0<2-2*v := by linarith [hv.2]
  have hs := Real.sqrt_pos.mpr pos
  have sq := Real.sq_sqrt pos.le
  have low : (b.f.lo:ℝ)^2*(2-2*(b.x.lo:ℝ)) ≤ 1 := by exact_mod_cast h.2.2.2.2.1
  have high : 1 ≤ (b.f.hi:ℝ)^2*(2-2*(b.x.hi:ℝ)) := by exact_mod_cast h.2.2.2.2.2
  have hl : ((b.f.lo:ℝ)*Real.sqrt (2-2*v))^2 ≤ 1 := by
    rw [mul_pow,sq]
    exact (mul_le_mul_of_nonneg_left (by linarith [hv.1]) (sq_nonneg _)).trans low
  have hh : 1 ≤ ((b.f.hi:ℝ)*Real.sqrt (2-2*v))^2 := by
    rw [mul_pow,sq]
    exact high.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (sq_nonneg _))
  have u : (0:ℝ)≤b.f.hi := by exact_mod_cast h.2.2.2.1
  constructor
  · rw [rad,← one_div]; apply (le_div_iff₀ hs).mpr; exact le_of_sq_le_sq (by simpa using hl) (by norm_num)
  · rw [rad,← one_div]; apply (div_le_iff₀ hs).mpr; exact le_of_sq_le_sq (by simpa using hh) (mul_nonneg u hs.le)

def linR (x y z : R) := (((R.pt 1).add x).sub y).sub z
def stepQ : ℚ := 1/(0.778-0.273608)
def zetaR (x : R) := ((R.pt 0.778).sub x).mul (.pt stepQ)
def xr (n : Nat) (x y z : Band) : R :=
  let A := ((R.pt ((n:ℚ)*((n-1:Nat):ℚ)*stepQ^2)).mul ((zetaR x.x).pow (n-2))).mul (linR x.x y.x z.x)
  let B := (R.pt (2*(n:ℚ)*stepQ)).mul ((zetaR x.x).pow (n-1))
  (((A.sub B).mul y.f).mul z.f)
def yr (n : Nat) (x y z : Band) : R :=
  let A := ((R.pt 3).mul (linR x.x y.x z.x)).sub ((R.pt 4).mul ((R.pt 1).sub y.x))
  (((zetaR x.x).pow n).mul A).mul (y.f.pow 5) |>.mul z.f

private theorem z_sound {b : R} {v : ℝ} (h : b.Holds v) : (zetaR b).Holds (zeta v) := by
  have z := R.mul_sound (R.sub_sound (R.pt_sound 0.778) h) (R.pt_sound stepQ)
  simpa [zetaR,zeta,stepQ,step] using z
private theorem l_sound {u v w : R} {x y z : ℝ} (hx : u.Holds x) (hy : v.Holds y) (hz : w.Holds z) :
    (linR u v w).Holds (lin x y z) := by
  simpa only [lin,Rat.cast_one,linR] using R.sub_sound (R.sub_sound (R.add_sound (R.pt_sound 1) hx) hy) hz

theorem xr_sound (n : Nat) {u v w : Band} (g : v.Good) (g' : w.Good)
    {x y z : ℝ} (hx : u.x.Holds x) (hy : v.x.Holds y) (hz : w.x.Holds z) :
    (xr n u v w).Holds (x2 n x y z) := by
  have h := R.sub_sound
    (R.mul_sound (R.mul_sound (R.pt_sound ((n:ℚ)*((n-1:Nat):ℚ)*stepQ^2)) (R.pow_sound (z_sound hx) (n-2))) (l_sound hx hy hz))
    (R.mul_sound (R.pt_sound (2*(n:ℚ)*stepQ)) (R.pow_sound (z_sound hx) (n-1)))
  simpa [xr,x2,step,stepQ] using R.mul_sound (R.mul_sound h (band_sound g hy)) (band_sound g' hz)

theorem yr_sound (n : Nat) {u v w : Band} (g : v.Good) (g' : w.Good)
    {x y z : ℝ} (hx : u.x.Holds x) (hy : v.x.Holds y) (hz : w.x.Holds z) :
    (yr n u v w).Holds (y2 n x y z) := by
  have h := R.sub_sound (R.mul_sound (R.pt_sound 3) (l_sound hx hy hz))
    (R.mul_sound (R.pt_sound 4) (R.sub_sound (R.pt_sound 1) hy))
  simpa [yr,y2] using R.mul_sound (R.mul_sound (R.mul_sound (R.pow_sound (z_sound hx) n) h) (R.pow_sound (band_sound g hy) 5)) (band_sound g' hz)

theorem alongX (n : Nat) {u v w : Band} (a : u.Good) (b : v.Good) (c : w.Good)
    {s y z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hy : v.x.Holds y) (hz : w.x.Holds z) :
    Bounded (segFor u.x a.1 hs) (fun x => val n x y z) (xr n u v w) :=
  ⟨_,_,fun x _ => derivX n x y z,fun x _ => derivX2 n x y z,fun _ hx => xr_sound n b c hx hy hz⟩

theorem alongY (n : Nat) {u v w : Band} (b : v.Good) (c : w.Good)
    {s x z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : u.x.Holds x) (hz : w.x.Holds z) :
    Bounded (segFor v.x b.1 hs) (fun y => val n x y z) (yr n u v w) := by
  have lt (y : ℝ) (hy : v.x.Holds y) : y<1 := hy.2.trans_lt (by exact_mod_cast b.2.1)
  exact ⟨_,_,fun y hy => derivY n x y z (lt y hy),fun y hy => derivY2 n x y z (lt y hy),
    fun _ hy => yr_sound n b c hx hy hz⟩

#print axioms alongY
end
end T20.Dihedral
