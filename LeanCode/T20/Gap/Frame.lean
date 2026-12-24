import T20.Gap.Ledger
import T20.SepHarmonicBase

/-! Anchor frames with a common oriented normal. -/
namespace T20.Gap
open Real Rank T20.Inner T20.Separation Finset Bern
open scoped RealInnerProductSpace
noncomputable section

def volume (x y z : V) :=
  (x 1*y 2 - x 2*y 1)*z 0 + (x 2*y 0-x 0*y 2)*z 1 + (x 0*y 1-x 1*y 0)*z 2

set_option maxHeartbeats 1500000 in
theorem volume_prod (x y u v : V) :
    volume x y u * volume x y v =
    (⟪x,x⟫*⟪y,y⟫-⟪x,y⟫^2)*⟪u,v⟫ -
    ⟪y,y⟫*⟪x,u⟫*⟪x,v⟫ - ⟪x,x⟫*⟪y,u⟫*⟪y,v⟫ +
    ⟪x,y⟫*(⟪x,u⟫*⟪y,v⟫+⟪y,u⟫*⟪x,v⟫) := by
  simp only [volume,Packed.inner_xyz]
  ring

theorem volume_unit {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (u v : V) :
    volume x y u * volume x y v = (1-⟪x,y⟫^2)*⟪u,v⟫ -
      ⟪x,u⟫*⟪x,v⟫ - ⟪y,u⟫*⟪y,v⟫ + ⟪x,y⟫*(⟪x,u⟫*⟪y,v⟫+⟪y,u⟫*⟪x,v⟫) := by
  simpa only [real_inner_self_eq_norm_sq, hx, hy, one_pow, one_mul] using volume_prod x y u v

theorem volume_square {x y u : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) :
    volume x y u ^ 2 = det ⟪x,y⟫ ⟪x,u⟫ ⟪y,u⟫ := by
  rw [sq,volume_unit hx hy,real_inner_self_eq_norm_sq,hu,det]
  ring

def direction (Y : Config) (i j : I) (n : V) (k : I) : ℂ :=
  ⟨(gram Y j k - gram Y i j * gram Y i k) / Real.sqrt (1 - gram Y i j ^ 2), ⟪n,Y k⟫⟩

def cross (x y : V) : V :=
  !₂[x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

def oriented (x y : V) (ε : ℝ) : V :=
  (ε / √(1 - ⟪x,y⟫^2)) • cross x y

theorem cross_inner (x y z : V) : ⟪cross x y,z⟫ = volume x y z := by
  simp [Packed.inner_xyz,cross,volume]

theorem oriented_inner (x y z : V) (ε : ℝ) :
    ⟪oriented x y ε,z⟫ = ε / √(1 - ⟪x,y⟫^2) * volume x y z := by
  rw [oriented,real_inner_smul_left,cross_inner]

theorem oriented_left (x y : V) (ε : ℝ) : ⟪oriented x y ε,x⟫ = 0 := by
  rw [oriented_inner, volume]
  ring

theorem oriented_right (x y : V) (ε : ℝ) : ⟪oriented x y ε,y⟫ = 0 := by
  rw [oriented_inner, volume]
  ring

theorem gram_det_nonneg {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ det ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ :=
  (sq_nonneg _).trans_eq (volume_square hx hy hz)

def chooseSign (x y c : V) : ℝ := if volume x y c < 0 then -1 else 1

theorem sign_sq (x y c : V) : chooseSign x y c ^ 2 = 1 :=
  if h : volume x y c < 0 then by norm_num [chooseSign,h]
  else by norm_num [chooseSign,h]

theorem normal_positive (x y c : V) : 0 ≤ ⟪oriented x y (chooseSign x y c), c⟫ :=
  have h : 0 ≤ chooseSign x y c * volume x y c :=
    if hn : volume x y c < 0 then by simpa [chooseSign,hn] using hn.le
    else by simpa [chooseSign,hn] using le_of_not_gt hn
  by simpa only [oriented_inner,div_mul_eq_mul_div] using!
    div_nonneg h (sqrt_nonneg (1 - ⟪x,y⟫^2))

theorem projected_square {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    {ε : ℝ} (hε : ε^2 = 1) (ht : 0 < 1-⟪x,y⟫^2) :
    (√(1-⟪x,y⟫^2)*⟪oriented x y ε,z⟫)^2 = det ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ :=
  have hn := (sqrt_pos.mpr ht).ne'
  by rw [oriented_inner,← mul_assoc,mul_div_cancel₀ ε hn,mul_pow,hε,one_mul,volume_square hx hy hz]

theorem frame_product {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (hε : ε^2 = 1) (ht : 0 < 1-⟪x,y⟫^2) (z v : V) :
    ((⟪y,z⟫ - ⟪x,y⟫ * ⟪x,z⟫) / √(1 - ⟪x,y⟫^2)) *
      ((⟪y,v⟫ - ⟪x,y⟫ * ⟪x,v⟫) / √(1 - ⟪x,y⟫^2)) +
      ⟪oriented x y ε,z⟫ * ⟪oriented x y ε,v⟫ = ⟪z,v⟫ - ⟪x,z⟫ * ⟪x,v⟫ := by
  rw [oriented_inner,oriented_inner,mul_mul_mul_comm (ε/_) (volume _ _ _),
    ← sq,div_pow,hε,sq_sqrt ht.le,div_mul_div_comm,← sq,sq_sqrt ht.le,volume_unit hx hy]
  field_simp [ht.ne']
  ring

def Frame (Y : Config) (i : I) (p : I → ℂ) : Prop :=
  ∀ j k, (p j).re * (p k).re + (p j).im * (p k).im =
    gram Y j k - gram Y i j * gram Y i k

variable {Y : Config} {i j : I}

theorem frame_of_direction (ha : admissible Y) {ε : ℝ} (hε : ε^2 = 1)
    (ht : 0 < 1 - gram Y i j ^ 2) :
    Frame Y i (direction Y i j (oriented (Y i) (Y j) ε)) :=
  fun k l => frame_product (ha.2 i) (ha.2 j) hε ht (Y k) (Y l)

theorem volume_reverse (x y z : V) : volume y x z = -volume x y z := by
  unfold volume
  ring

theorem oriented_flip (x y : V) (ε : ℝ) :
    oriented y x (-ε) = oriented x y ε :=
  ext_inner_right ℝ fun z => by
    rw [oriented_inner,oriented_inner,volume_reverse,real_inner_comm y x]
    ring

theorem frame_other (ha : admissible Y) {ε : ℝ} (hε : ε^2 = 1)
    (ht : 0 < 1 - gram Y i j ^ 2) :
    Frame Y j (direction Y j i (oriented (Y i) (Y j) ε)) :=
  have ht' : 0 < 1 - gram Y j i ^ 2 := by
    rw [exchange Y i j]
    exact ht
  have hε' : (-ε)^2 = 1 := (neg_sq _).trans hε
  by simpa only [oriented_flip] using frame_of_direction ha hε' ht'

theorem Frame.norm {p : I → ℂ} (hf : Frame Y i p) (ha : admissible Y) (k : I) :
    Complex.normSq (p k) = 1 - gram Y i k ^ 2 := by
  simpa only [Complex.normSq_apply, show ∀ i, gram Y i i = 1 from diag ha, sq] using hf k k

theorem Frame.harmonic {p : I → ℂ} (hf : Frame Y i p) (ha : admissible Y) (k l : I)
    (m : ℕ) : Inner.Q m (gram Y i k) (gram Y i l) (gram Y k l) =
      (p k ^ m).re * (p l ^ m).re + (p k ^ m).im * (p l ^ m).im :=
  have hr : (p k * (starRingEnd ℂ) (p l)).re =
      gram Y k l - gram Y i k * gram Y i l := by
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im,mul_neg,sub_neg_eq_add]
      using hf k l
  have hn : Complex.normSq (p k * (starRingEnd ℂ) (p l)) =
      (1 - gram Y i k ^ 2) * (1 - gram Y i l ^ 2) := by
    rw [map_mul, Complex.normSq_conj, hf.norm ha, hf.norm ha]
  by rw [show Inner.Q m _ _ _ = _ from TerminalRooted.circle_power _ _ _ _ hr hn m, mul_pow, ← map_pow,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

end
end T20.Gap
