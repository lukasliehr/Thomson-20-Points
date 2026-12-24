import T20.SepRadials

open Real
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


private theorem regroup (n m k : ℕ) (hn : n = k + m) (c a b f g : ℝ) :
    (c*a^n*b^m)*(f*g) = c*(a^k*f)*((a*b)^m*g) := by
  rw [hn, pow_add, mul_pow]
  ring

private theorem twiceRoot {t : ℝ} (h : 0 < t) :
    2 * (√(t/2))^2 = t := by
  rw [Real.sq_sqrt (by linarith : 0 ≤ t/2)]
  ring

private theorem root_pos {t : ℝ} (h : 0 < t) : 0 < √(t/2) :=
  Real.sqrt_pos.mpr (by linarith)

def mode1m0 (A B P Q : ℝ) :=
  radial1m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode1m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^1 * (√((1-t)/2))^0) *
       (amp1m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 4 * mode1m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 1 0 1 rfl,
    radial1m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode1m0, axisA, axisB]
  ring

def mode2m0 (A B P Q : ℝ) :=
  radial2m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode2m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^2 * (√((1-t)/2))^0) *
       (amp2m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 32 * mode2m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 2 0 2 rfl,
    radial2m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode2m0, axisA, axisB]
  ring

def mode2m2 (A B P Q : ℝ) :=
  radial2m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode2m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^2 * (√((1-t)/2))^2) *
       (amp2m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 32 * mode2m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 2 2 0 rfl,
    radial2m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode2m2, axisA, axisB]
  ring

def mode3m0 (A B P Q : ℝ) :=
  radial3m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode3m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^3 * (√((1-t)/2))^0) *
       (amp3m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 128 * mode3m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 3 0 3 rfl,
    radial3m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode3m0, axisA, axisB]
  ring

def mode3m2 (A B P Q : ℝ) :=
  radial3m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode3m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^3 * (√((1-t)/2))^2) *
       (amp3m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 128 * mode3m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 3 2 1 rfl,
    radial3m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode3m2, axisA, axisB]
  ring

def mode4m0 (A B P Q : ℝ) :=
  radial4m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode4m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^4 * (√((1-t)/2))^0) *
       (amp4m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 2048 * mode4m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 4 0 4 rfl,
    radial4m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode4m0, axisA, axisB]
  ring

def mode4m2 (A B P Q : ℝ) :=
  radial4m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode4m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^4 * (√((1-t)/2))^2) *
       (amp4m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 1024 * mode4m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 4 2 2 rfl,
    radial4m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode4m2, axisA, axisB]
  ring

def mode4m4 (A B P Q : ℝ) :=
  radial4m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode4m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^4 * (√((1-t)/2))^4) *
       (amp4m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 1024 * mode4m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 4 4 0 rfl,
    radial4m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode4m4, axisA, axisB]
  ring

def mode5m0 (A B P Q : ℝ) :=
  radial5m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode5m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^5 * (√((1-t)/2))^0) *
       (amp5m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 8192 * mode5m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 5 0 5 rfl,
    radial5m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode5m0, axisA, axisB]
  ring

def mode5m2 (A B P Q : ℝ) :=
  radial5m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode5m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^5 * (√((1-t)/2))^2) *
       (amp5m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 4096 * mode5m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 5 2 3 rfl,
    radial5m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode5m2, axisA, axisB]
  ring

def mode5m4 (A B P Q : ℝ) :=
  radial5m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode5m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^5 * (√((1-t)/2))^4) *
       (amp5m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 4096 * mode5m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 5 4 1 rfl,
    radial5m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode5m4, axisA, axisB]
  ring

def mode6m0 (A B P Q : ℝ) :=
  radial6m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode6m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^0) *
       (amp6m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 65536 * mode6m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 0 6 rfl,
    radial6m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m0, axisA, axisB]
  ring

def mode6m2 (A B P Q : ℝ) :=
  radial6m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode6m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^2) *
       (amp6m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 65536 * mode6m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 2 4 rfl,
    radial6m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m2, axisA, axisB]
  ring

def mode6m4 (A B P Q : ℝ) :=
  radial6m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode6m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^4) *
       (amp6m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 32768 * mode6m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 4 2 rfl,
    radial6m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m4, axisA, axisB]
  ring

def mode6m6 (A B P Q : ℝ) :=
  radial6m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode6m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^6) *
       (amp6m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 32768 * mode6m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 6 0 rfl,
    radial6m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m6, axisA, axisB]
  ring

def mode7m0 (A B P Q : ℝ) :=
  radial7m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode7m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^0) *
       (amp7m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 262144 * mode7m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 0 7 rfl,
    radial7m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m0, axisA, axisB]
  ring

def mode7m2 (A B P Q : ℝ) :=
  radial7m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode7m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^2) *
       (amp7m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 262144 * mode7m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 2 5 rfl,
    radial7m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m2, axisA, axisB]
  ring

def mode7m4 (A B P Q : ℝ) :=
  radial7m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode7m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^4) *
       (amp7m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 131072 * mode7m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 4 3 rfl,
    radial7m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m4, axisA, axisB]
  ring

def mode7m6 (A B P Q : ℝ) :=
  radial7m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode7m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^6) *
       (amp7m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 131072 * mode7m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 6 1 rfl,
    radial7m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m6, axisA, axisB]
  ring

def mode9m0 (A B P Q : ℝ) :=
  radial9m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode9m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^9 * (√((1-t)/2))^0) *
       (amp9m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 33554432 * mode9m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 9 0 9 rfl,
    radial9m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode9m0, axisA, axisB]
  ring

def mode9m2 (A B P Q : ℝ) :=
  radial9m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode9m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^9 * (√((1-t)/2))^2) *
       (amp9m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 8388608 * mode9m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 9 2 7 rfl,
    radial9m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode9m2, axisA, axisB]
  ring

def mode9m4 (A B P Q : ℝ) :=
  radial9m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode9m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^9 * (√((1-t)/2))^4) *
       (amp9m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 8388608 * mode9m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 9 4 5 rfl,
    radial9m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode9m4, axisA, axisB]
  ring

def mode9m6 (A B P Q : ℝ) :=
  radial9m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode9m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^9 * (√((1-t)/2))^6) *
       (amp9m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 4194304 * mode9m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 9 6 3 rfl,
    radial9m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode9m6, axisA, axisB]
  ring

def mode9m8 (A B P Q : ℝ) :=
  radial9m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode9m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^9 * (√((1-t)/2))^8) *
       (amp9m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 4194304 * mode9m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 9 8 1 rfl,
    radial9m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode9m8, axisA, axisB]
  ring

def mode10m0 (A B P Q : ℝ) :=
  radial10m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode10m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^0) *
       (amp10m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 268435456 * mode10m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 0 10 rfl,
    radial10m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m0, axisA, axisB]
  ring

def mode10m2 (A B P Q : ℝ) :=
  radial10m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode10m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^2) *
       (amp10m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 268435456 * mode10m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 2 8 rfl,
    radial10m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m2, axisA, axisB]
  ring

def mode10m4 (A B P Q : ℝ) :=
  radial10m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode10m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^4) *
       (amp10m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 67108864 * mode10m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 4 6 rfl,
    radial10m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m4, axisA, axisB]
  ring

def mode10m6 (A B P Q : ℝ) :=
  radial10m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode10m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^6) *
       (amp10m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 67108864 * mode10m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 6 4 rfl,
    radial10m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m6, axisA, axisB]
  ring

def mode10m8 (A B P Q : ℝ) :=
  radial10m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode10m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^8) *
       (amp10m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 33554432 * mode10m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 8 2 rfl,
    radial10m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m8, axisA, axisB]
  ring

def mode10m10 (A B P Q : ℝ) :=
  radial10m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode10m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^10) *
       (amp10m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 33554432 * mode10m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 10 0 rfl,
    radial10m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m10, axisA, axisB]
  ring

def mode11m0 (A B P Q : ℝ) :=
  radial11m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode11m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^0) *
       (amp11m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 1073741824 * mode11m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 0 11 rfl,
    radial11m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m0, axisA, axisB]
  ring

def mode11m2 (A B P Q : ℝ) :=
  radial11m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode11m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^2) *
       (amp11m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 1073741824 * mode11m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 2 9 rfl,
    radial11m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m2, axisA, axisB]
  ring

def mode11m4 (A B P Q : ℝ) :=
  radial11m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode11m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^4) *
       (amp11m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 268435456 * mode11m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 4 7 rfl,
    radial11m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m4, axisA, axisB]
  ring

def mode11m6 (A B P Q : ℝ) :=
  radial11m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode11m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^6) *
       (amp11m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 268435456 * mode11m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 6 5 rfl,
    radial11m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m6, axisA, axisB]
  ring

def mode11m8 (A B P Q : ℝ) :=
  radial11m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode11m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^8) *
       (amp11m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 134217728 * mode11m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 8 3 rfl,
    radial11m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m8, axisA, axisB]
  ring

def mode11m10 (A B P Q : ℝ) :=
  radial11m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode11m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^10) *
       (amp11m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 134217728 * mode11m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 10 1 rfl,
    radial11m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m10, axisA, axisB]
  ring

end T20.Separation
