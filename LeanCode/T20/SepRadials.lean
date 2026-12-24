import T20.SepOrders

/-! Clear the square roots separately for each harmonic order. -/
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


def axisA (r s : ℝ) := 2*(r+s)
def axisB (r s : ℝ) := 2*(r-s)
def azX (b p : ℝ) := p*b^2
def azW (a p q : ℝ) := q*(8*p-a^2)

theorem sqrt_coord {t : ℝ} (h : 0 < t) (r : ℝ) :
    (r / Real.sqrt (2*t)) = (2*r) / (4*Real.sqrt (t/2)) := by
  rw [show (2:ℝ)*t = 2^2*(t/2) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp <;> ring

def wave0 (_X _W : ℝ) : ℝ := 1

theorem wave0_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^0 * radial (A/(4*p)) (B/(4*q)) 0 =
      wave0 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1 := by
  norm_num [wave0, radial]

def wave2 (X W : ℝ) : ℝ := (2*X + (-1)*W)

theorem wave2_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^2 * radial (A/(4*p)) (B/(4*q)) 2 =
      wave2 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 32 := by
  simp only [wave2, radial, azX, azW]
  field_simp <;> ring

def wave4 (X W : ℝ) : ℝ := (8*X^2 + ((-8)*X*W + 1*W^2))

theorem wave4_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^4 * radial (A/(4*p)) (B/(4*q)) 4 =
      wave4 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1024 := by
  simp only [wave4, radial, azX, azW]
  field_simp <;> ring

def wave6 (X W : ℝ) : ℝ := ((32*X^3 + (-48)*X^2*W) + (18*X*W^2 + (-1)*W^3))

theorem wave6_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^6 * radial (A/(4*p)) (B/(4*q)) 6 =
      wave6 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 32768 := by
  simp only [wave6, radial, azX, azW]
  field_simp <;> ring

def wave8 (X W : ℝ) : ℝ := ((128*X^4 + (-256)*X^3*W) + (160*X^2*W^2 + ((-32)*X*W^3 + 1*W^4)))

theorem wave8_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^8 * radial (A/(4*p)) (B/(4*q)) 8 =
      wave8 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 1048576 := by
  simp only [wave8, radial, azX, azW]
  field_simp <;> ring

def wave10 (X W : ℝ) : ℝ := ((512*X^5 + ((-1280)*X^4*W + 1120*X^3*W^2)) + ((-400)*X^2*W^3 + (50*X*W^4 + (-1)*W^5)))

theorem wave10_eq (A B p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p*q)^10 * radial (A/(4*p)) (B/(4*q)) 10 =
      wave10 (azX B (2*p^2)) (azW A (2*p^2) (2*q^2)) / 33554432 := by
  simp only [wave10, radial, azX, azW]
  field_simp <;> ring

def radial1m0 (A P : ℝ) : ℝ := 1*A

theorem radial1m0_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp1m0 (A/(4*p)) =
      radial1m0 A (2*p^2) / 4 := by
  simp only [radial1m0, amp1m0]
  field_simp <;> ring

def radial2m0 (A P : ℝ) : ℝ := ((-8)*P + 3*A^2)

theorem radial2m0_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp2m0 (A/(4*p)) =
      radial2m0 A (2*p^2) / 32 := by
  simp only [radial2m0, amp2m0]
  field_simp <;> ring

def radial2m2 (_A _P : ℝ) : ℝ := 3

theorem radial2m2_eq (A p : ℝ) (hp : 0 < p) :
    p^0 * amp2m2 (A/(4*p)) =
      radial2m2 A (2*p^2) / 1 := by
  simp only [radial2m2, amp2m2]
  field_simp <;> ring

def radial3m0 (A P : ℝ) : ℝ := ((-24)*A*P + 5*A^3)

theorem radial3m0_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp3m0 (A/(4*p)) =
      radial3m0 A (2*p^2) / 128 := by
  simp only [radial3m0, amp3m0]
  field_simp <;> ring

def radial3m2 (A P : ℝ) : ℝ := 15*A

theorem radial3m2_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp3m2 (A/(4*p)) =
      radial3m2 A (2*p^2) / 4 := by
  simp only [radial3m2, amp3m2]
  field_simp <;> ring

def radial4m0 (A P : ℝ) : ℝ := (192*P^2 + ((-240)*A^2*P + 35*A^4))

theorem radial4m0_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp4m0 (A/(4*p)) =
      radial4m0 A (2*p^2) / 2048 := by
  simp only [radial4m0, amp4m0]
  field_simp <;> ring

def radial4m2 (A P : ℝ) : ℝ := ((-120)*P + 105*A^2)

theorem radial4m2_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp4m2 (A/(4*p)) =
      radial4m2 A (2*p^2) / 32 := by
  simp only [radial4m2, amp4m2]
  field_simp <;> ring

def radial4m4 (_A _P : ℝ) : ℝ := 105

theorem radial4m4_eq (A p : ℝ) (hp : 0 < p) :
    p^0 * amp4m4 (A/(4*p)) =
      radial4m4 A (2*p^2) / 1 := by
  simp only [radial4m4, amp4m4]
  field_simp <;> ring

def radial5m0 (A P : ℝ) : ℝ := (960*A*P^2 + ((-560)*A^3*P + 63*A^5))

theorem radial5m0_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp5m0 (A/(4*p)) =
      radial5m0 A (2*p^2) / 8192 := by
  simp only [radial5m0, amp5m0]
  field_simp <;> ring

def radial5m2 (A P : ℝ) : ℝ := ((-840)*A*P + 315*A^3)

theorem radial5m2_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp5m2 (A/(4*p)) =
      radial5m2 A (2*p^2) / 128 := by
  simp only [radial5m2, amp5m2]
  field_simp <;> ring

def radial5m4 (A P : ℝ) : ℝ := 945*A

theorem radial5m4_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp5m4 (A/(4*p)) =
      radial5m4 A (2*p^2) / 4 := by
  simp only [radial5m4, amp5m4]
  field_simp <;> ring

def radial6m0 (A P : ℝ) : ℝ := (((-2560)*P^3 + 6720*A^2*P^2) + ((-2520)*A^4*P + 231*A^6))

theorem radial6m0_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp6m0 (A/(4*p)) =
      radial6m0 A (2*p^2) / 65536 := by
  simp only [radial6m0, amp6m0]
  field_simp <;> ring

def radial6m2 (A P : ℝ) : ℝ := (6720*P^2 + ((-15120)*A^2*P + 3465*A^4))

theorem radial6m2_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp6m2 (A/(4*p)) =
      radial6m2 A (2*p^2) / 2048 := by
  simp only [radial6m2, amp6m2]
  field_simp <;> ring

def radial6m4 (A P : ℝ) : ℝ := ((-7560)*P + 10395*A^2)

theorem radial6m4_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp6m4 (A/(4*p)) =
      radial6m4 A (2*p^2) / 32 := by
  simp only [radial6m4, amp6m4]
  field_simp <;> ring

def radial6m6 (_A _P : ℝ) : ℝ := 10395

theorem radial6m6_eq (A p : ℝ) (hp : 0 < p) :
    p^0 * amp6m6 (A/(4*p)) =
      radial6m6 A (2*p^2) / 1 := by
  simp only [radial6m6, amp6m6]
  field_simp <;> ring

def radial7m0 (A P : ℝ) := (((-17920)*A*P^3 + 20160*A^3*P^2) + ((-5544)*A^5*P + 429*A^7))

theorem radial7m0_eq (A p : ℝ) (hp : 0 < p) :
    p^7 * amp7m0 (A/(4*p)) =
      radial7m0 A (2*p^2) / 262144 := by
  simp only [radial7m0, amp7m0]
  field_simp <;> ring

def radial7m2 (A P : ℝ) := (60480*A*P^2 + ((-55440)*A^3*P + 9009*A^5))

theorem radial7m2_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp7m2 (A/(4*p)) =
      radial7m2 A (2*p^2) / 8192 := by
  simp only [radial7m2, amp7m2]
  field_simp <;> ring

def radial7m4 (A P : ℝ) := ((-83160)*A*P + 45045*A^3)

theorem radial7m4_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp7m4 (A/(4*p)) =
      radial7m4 A (2*p^2) / 128 := by
  simp only [radial7m4, amp7m4]
  field_simp <;> ring

def radial7m6 (A P : ℝ) := 135135*A

theorem radial7m6_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp7m6 (A/(4*p)) =
      radial7m6 A (2*p^2) / 4 := by
  simp only [radial7m6, amp7m6]
  field_simp <;> ring

def radial9m0 (A P : ℝ) : ℝ := ((1290240*A*P^4 + (-2365440)*A^3*P^3) + (1153152*A^5*P^2 + ((-205920)*A^7*P + 12155*A^9)))

theorem radial9m0_eq (A p : ℝ) (hp : 0 < p) :
    p^9 * amp9m0 (A/(4*p)) =
      radial9m0 A (2*p^2) / 33554432 := by
  simp only [radial9m0, amp9m0]
  field_simp <;> ring

def radial9m2 (A P : ℝ) : ℝ := (((-1774080)*A*P^3 + 2882880*A^3*P^2) + ((-1081080)*A^5*P + 109395*A^7))

theorem radial9m2_eq (A p : ℝ) (hp : 0 < p) :
    p^7 * amp9m2 (A/(4*p)) =
      radial9m2 A (2*p^2) / 262144 := by
  simp only [radial9m2, amp9m2]
  field_simp <;> ring

def radial9m4 (A P : ℝ) : ℝ := (8648640*A*P^2 + ((-10810800)*A^3*P + 2297295*A^5))

theorem radial9m4_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp9m4 (A/(4*p)) =
      radial9m4 A (2*p^2) / 8192 := by
  simp only [radial9m4, amp9m4]
  field_simp <;> ring

def radial9m6 (A P : ℝ) : ℝ := ((-16216200)*A*P + 11486475*A^3)

theorem radial9m6_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp9m6 (A/(4*p)) =
      radial9m6 A (2*p^2) / 128 := by
  simp only [radial9m6, amp9m6]
  field_simp <;> ring

def radial9m8 (A P : ℝ) : ℝ := 34459425*A

theorem radial9m8_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp9m8 (A/(4*p)) =
      radial9m8 A (2*p^2) / 4 := by
  simp only [radial9m8, amp9m8]
  field_simp <;> ring

def radial10m0 (A P : ℝ) : ℝ := (((-2064384)*P^5 + (14192640*A^2*P^4 + (-15375360)*A^4*P^3)) + (5765760*A^6*P^2 + ((-875160)*A^8*P + 46189*A^10)))

theorem radial10m0_eq (A p : ℝ) (hp : 0 < p) :
    p^10 * amp10m0 (A/(4*p)) =
      radial10m0 A (2*p^2) / 268435456 := by
  simp only [radial10m0, amp10m0]
  field_simp <;> ring

def radial10m2 (A P : ℝ) : ℝ := ((14192640*P^4 + (-92252160)*A^2*P^3) + (86486400*A^4*P^2 + ((-24504480)*A^6*P + 2078505*A^8)))

theorem radial10m2_eq (A p : ℝ) (hp : 0 < p) :
    p^8 * amp10m2 (A/(4*p)) =
      radial10m2 A (2*p^2) / 8388608 := by
  simp only [radial10m2, amp10m2]
  field_simp <;> ring

def radial10m4 (A P : ℝ) : ℝ := (((-23063040)*P^3 + 129729600*A^2*P^2) + ((-91891800)*A^4*P + 14549535*A^6))

theorem radial10m4_eq (A p : ℝ) (hp : 0 < p) :
    p^6 * amp10m4 (A/(4*p)) =
      radial10m4 A (2*p^2) / 65536 := by
  simp only [radial10m4, amp10m4]
  field_simp <;> ring

def radial10m6 (A P : ℝ) : ℝ := (129729600*P^2 + ((-551350800)*A^2*P + 218243025*A^4))

theorem radial10m6_eq (A p : ℝ) (hp : 0 < p) :
    p^4 * amp10m6 (A/(4*p)) =
      radial10m6 A (2*p^2) / 2048 := by
  simp only [radial10m6, amp10m6]
  field_simp <;> ring

def radial10m8 (A P : ℝ) : ℝ := ((-275675400)*P + 654729075*A^2)

theorem radial10m8_eq (A p : ℝ) (hp : 0 < p) :
    p^2 * amp10m8 (A/(4*p)) =
      radial10m8 A (2*p^2) / 32 := by
  simp only [radial10m8, amp10m8]
  field_simp <;> ring

def radial10m10 (_A _P : ℝ) : ℝ := 654729075

theorem radial10m10_eq (A p : ℝ) (hp : 0 < p) :
    p^0 * amp10m10 (A/(4*p)) =
      radial10m10 A (2*p^2) / 1 := by
  simp only [radial10m10, amp10m10]
  field_simp <;> ring

def radial11m0 (A P : ℝ) : ℝ := (((-22708224)*A*P^5 + (61501440*A^3*P^4 + (-46126080)*A^5*P^3)) + (14002560*A^7*P^2 + ((-1847560)*A^9*P + 88179*A^11)))

theorem radial11m0_eq (A p : ℝ) (hp : 0 < p) :
    p^11 * amp11m0 (A/(4*p)) =
      radial11m0 A (2*p^2) / 1073741824 := by
  simp only [radial11m0, amp11m0]
  field_simp <;> ring

def radial11m2 (A P : ℝ) : ℝ := ((184504320*A*P^4 + (-461260800)*A^3*P^3) + (294053760*A^5*P^2 + ((-66512160)*A^7*P + 4849845*A^9)))

theorem radial11m2_eq (A p : ℝ) (hp : 0 < p) :
    p^9 * amp11m2 (A/(4*p)) =
      radial11m2 A (2*p^2) / 33554432 := by
  simp only [radial11m2, amp11m2]
  field_simp <;> ring

def radial11m4 (A P : ℝ) : ℝ := (((-345945600)*A*P^3 + 735134400*A^3*P^2) + ((-349188840)*A^5*P + 43648605*A^7))

theorem radial11m4_eq (A p : ℝ) (hp : 0 < p) :
    p^7 * amp11m4 (A/(4*p)) =
      radial11m4 A (2*p^2) / 262144 := by
  simp only [radial11m4, amp11m4]
  field_simp <;> ring

def radial11m6 (A P : ℝ) : ℝ := (2205403200*A*P^2 + ((-3491888400)*A^3*P + 916620705*A^5))

theorem radial11m6_eq (A p : ℝ) (hp : 0 < p) :
    p^5 * amp11m6 (A/(4*p)) =
      radial11m6 A (2*p^2) / 8192 := by
  simp only [radial11m6, amp11m6]
  field_simp <;> ring

def radial11m8 (A P : ℝ) : ℝ := ((-5237832600)*A*P + 4583103525*A^3)

theorem radial11m8_eq (A p : ℝ) (hp : 0 < p) :
    p^3 * amp11m8 (A/(4*p)) =
      radial11m8 A (2*p^2) / 128 := by
  simp only [radial11m8, amp11m8]
  field_simp <;> ring

def radial11m10 (A P : ℝ) : ℝ := 13749310575*A

theorem radial11m10_eq (A p : ℝ) (hp : 0 < p) :
    p^1 * amp11m10 (A/(4*p)) =
      radial11m10 A (2*p^2) / 4 := by
  simp only [radial11m10, amp11m10]
  field_simp <;> ring

end T20.Separation
