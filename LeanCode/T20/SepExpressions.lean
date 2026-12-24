import T20.SepKronecker
import T20.SepRadials

open T20.Separation.Poly
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


namespace Exact
def x : Expr := .var 0
def y : Expr := .var 1
def t : Expr := .var 2

def A := Expr.lit 4 + -(x^2) + -(y^2)
def B := y^2 + -(x^2)
def P := Expr.lit 1 + t
def Q := Expr.lit 1 + -t
def X := P*B^2
def W := Q*(Expr.lit 8*P + -(A^2))

def eWave0 : Expr := (Expr.lit 1)

theorem eWave0_eq (u v z : ℝ) :
    eWave0.value u v z = wave0 (X.value u v z) (W.value u v z) := by
  simp only [eWave0, wave0, Expr.v_lit]
  ring

def eWave2 : Expr := ((Expr.lit 2)*X + (-(Expr.lit 1))*W)

theorem eWave2_eq (u v z : ℝ) :
    eWave2.value u v z = wave2 (X.value u v z) (W.value u v z) := by
  simp only [eWave2, wave2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit]
  ring

def eWave4 : Expr := ((Expr.lit 8)*X^2 + ((-(Expr.lit 8))*X*W + (Expr.lit 1)*W^2))

theorem eWave4_eq (u v z : ℝ) :
    eWave4.value u v z = wave4 (X.value u v z) (W.value u v z) := by
  simp only [eWave4, wave4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave6 : Expr := (((Expr.lit 32)*X^3 + (-(Expr.lit 48))*X^2*W) + ((Expr.lit 18)*X*W^2 + (-(Expr.lit 1))*W^3))

theorem eWave6_eq (u v z : ℝ) :
    eWave6.value u v z = wave6 (X.value u v z) (W.value u v z) := by
  simp only [eWave6, wave6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave8 : Expr := (((Expr.lit 128)*X^4 + (-(Expr.lit 256))*X^3*W) + ((Expr.lit 160)*X^2*W^2 + ((-(Expr.lit 32))*X*W^3 + (Expr.lit 1)*W^4)))

theorem eWave8_eq (u v z : ℝ) :
    eWave8.value u v z = wave8 (X.value u v z) (W.value u v z) := by
  simp only [eWave8, wave8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eWave10 : Expr := (((Expr.lit 512)*X^5 + ((-(Expr.lit 1280))*X^4*W + (Expr.lit 1120)*X^3*W^2)) + ((-(Expr.lit 400))*X^2*W^3 + ((Expr.lit 50)*X*W^4 + (-(Expr.lit 1))*W^5)))

theorem eWave10_eq (u v z : ℝ) :
    eWave10.value u v z = wave10 (X.value u v z) (W.value u v z) := by
  simp only [eWave10, wave10, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad1m0 : Expr := (Expr.lit 1)*A

theorem eRad1m0_eq (u v z : ℝ) :
    eRad1m0.value u v z = radial1m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad1m0, radial1m0, Expr.v_mul, Expr.v_lit]
  ring

def eRad2m0 : Expr := ((-(Expr.lit 8))*P + (Expr.lit 3)*A^2)

theorem eRad2m0_eq (u v z : ℝ) :
    eRad2m0.value u v z = radial2m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad2m0, radial2m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad2m2 : Expr := (Expr.lit 3)

theorem eRad2m2_eq (u v z : ℝ) :
    eRad2m2.value u v z = radial2m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad2m2, radial2m2, Expr.v_lit]
  ring

def eRad3m0 : Expr := ((-(Expr.lit 24))*A*P + (Expr.lit 5)*A^3)

theorem eRad3m0_eq (u v z : ℝ) :
    eRad3m0.value u v z = radial3m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad3m0, radial3m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad3m2 : Expr := (Expr.lit 15)*A

theorem eRad3m2_eq (u v z : ℝ) :
    eRad3m2.value u v z = radial3m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad3m2, radial3m2, Expr.v_mul, Expr.v_lit]
  ring

def eRad4m0 : Expr := ((Expr.lit 192)*P^2 + ((-(Expr.lit 240))*A^2*P + (Expr.lit 35)*A^4))

theorem eRad4m0_eq (u v z : ℝ) :
    eRad4m0.value u v z = radial4m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad4m0, radial4m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad4m2 : Expr := ((-(Expr.lit 120))*P + (Expr.lit 105)*A^2)

theorem eRad4m2_eq (u v z : ℝ) :
    eRad4m2.value u v z = radial4m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad4m2, radial4m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad4m4 : Expr := (Expr.lit 105)

theorem eRad4m4_eq (u v z : ℝ) :
    eRad4m4.value u v z = radial4m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad4m4, radial4m4, Expr.v_lit]
  ring

def eRad5m0 : Expr := ((Expr.lit 960)*A*P^2 + ((-(Expr.lit 560))*A^3*P + (Expr.lit 63)*A^5))

theorem eRad5m0_eq (u v z : ℝ) :
    eRad5m0.value u v z = radial5m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad5m0, radial5m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad5m2 : Expr := ((-(Expr.lit 840))*A*P + (Expr.lit 315)*A^3)

theorem eRad5m2_eq (u v z : ℝ) :
    eRad5m2.value u v z = radial5m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad5m2, radial5m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad5m4 : Expr := (Expr.lit 945)*A

theorem eRad5m4_eq (u v z : ℝ) :
    eRad5m4.value u v z = radial5m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad5m4, radial5m4, Expr.v_mul, Expr.v_lit]
  ring

def eRad6m0 : Expr := (((-(Expr.lit 2560))*P^3 + (Expr.lit 6720)*A^2*P^2) + ((-(Expr.lit 2520))*A^4*P + (Expr.lit 231)*A^6))

theorem eRad6m0_eq (u v z : ℝ) :
    eRad6m0.value u v z = radial6m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m0, radial6m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad6m2 : Expr := ((Expr.lit 6720)*P^2 + ((-(Expr.lit 15120))*A^2*P + (Expr.lit 3465)*A^4))

theorem eRad6m2_eq (u v z : ℝ) :
    eRad6m2.value u v z = radial6m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m2, radial6m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad6m4 : Expr := ((-(Expr.lit 7560))*P + (Expr.lit 10395)*A^2)

theorem eRad6m4_eq (u v z : ℝ) :
    eRad6m4.value u v z = radial6m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m4, radial6m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad6m6 : Expr := (Expr.lit 10395)

theorem eRad6m6_eq (u v z : ℝ) :
    eRad6m6.value u v z = radial6m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad6m6, radial6m6, Expr.v_lit]
  ring

def eRad7m0 : Expr := (((-(Expr.lit 17920))*A*P^3 + (Expr.lit 20160)*A^3*P^2) + ((-(Expr.lit 5544))*A^5*P + (Expr.lit 429)*A^7))

theorem eRad7m0_eq (u v z : ℝ) :
    eRad7m0.value u v z = radial7m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m0, radial7m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad7m2 : Expr := ((Expr.lit 60480)*A*P^2 + ((-(Expr.lit 55440))*A^3*P + (Expr.lit 9009)*A^5))

theorem eRad7m2_eq (u v z : ℝ) :
    eRad7m2.value u v z = radial7m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m2, radial7m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad7m4 : Expr := ((-(Expr.lit 83160))*A*P + (Expr.lit 45045)*A^3)

theorem eRad7m4_eq (u v z : ℝ) :
    eRad7m4.value u v z = radial7m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m4, radial7m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad7m6 : Expr := (Expr.lit 135135)*A

theorem eRad7m6_eq (u v z : ℝ) :
    eRad7m6.value u v z = radial7m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad7m6, radial7m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad9m0 : Expr := (((Expr.lit 1290240)*A*P^4 + (-(Expr.lit 2365440))*A^3*P^3) + ((Expr.lit 1153152)*A^5*P^2 + ((-(Expr.lit 205920))*A^7*P + (Expr.lit 12155)*A^9)))

theorem eRad9m0_eq (u v z : ℝ) :
    eRad9m0.value u v z = radial9m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad9m0, radial9m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad9m2 : Expr := (((-(Expr.lit 1774080))*A*P^3 + (Expr.lit 2882880)*A^3*P^2) + ((-(Expr.lit 1081080))*A^5*P + (Expr.lit 109395)*A^7))

theorem eRad9m2_eq (u v z : ℝ) :
    eRad9m2.value u v z = radial9m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad9m2, radial9m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad9m4 : Expr := ((Expr.lit 8648640)*A*P^2 + ((-(Expr.lit 10810800))*A^3*P + (Expr.lit 2297295)*A^5))

theorem eRad9m4_eq (u v z : ℝ) :
    eRad9m4.value u v z = radial9m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad9m4, radial9m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad9m6 : Expr := ((-(Expr.lit 16216200))*A*P + (Expr.lit 11486475)*A^3)

theorem eRad9m6_eq (u v z : ℝ) :
    eRad9m6.value u v z = radial9m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad9m6, radial9m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad9m8 : Expr := (Expr.lit 34459425)*A

theorem eRad9m8_eq (u v z : ℝ) :
    eRad9m8.value u v z = radial9m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad9m8, radial9m8, Expr.v_mul, Expr.v_lit]
  ring

def eRad10m0 : Expr := (((-(Expr.lit 2064384))*P^5 + ((Expr.lit 14192640)*A^2*P^4 + (-(Expr.lit 15375360))*A^4*P^3)) + ((Expr.lit 5765760)*A^6*P^2 + ((-(Expr.lit 875160))*A^8*P + (Expr.lit 46189)*A^10)))

theorem eRad10m0_eq (u v z : ℝ) :
    eRad10m0.value u v z = radial10m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m0, radial10m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m2 : Expr := (((Expr.lit 14192640)*P^4 + (-(Expr.lit 92252160))*A^2*P^3) + ((Expr.lit 86486400)*A^4*P^2 + ((-(Expr.lit 24504480))*A^6*P + (Expr.lit 2078505)*A^8)))

theorem eRad10m2_eq (u v z : ℝ) :
    eRad10m2.value u v z = radial10m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m2, radial10m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m4 : Expr := (((-(Expr.lit 23063040))*P^3 + (Expr.lit 129729600)*A^2*P^2) + ((-(Expr.lit 91891800))*A^4*P + (Expr.lit 14549535)*A^6))

theorem eRad10m4_eq (u v z : ℝ) :
    eRad10m4.value u v z = radial10m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m4, radial10m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m6 : Expr := ((Expr.lit 129729600)*P^2 + ((-(Expr.lit 551350800))*A^2*P + (Expr.lit 218243025)*A^4))

theorem eRad10m6_eq (u v z : ℝ) :
    eRad10m6.value u v z = radial10m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m6, radial10m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m8 : Expr := ((-(Expr.lit 275675400))*P + (Expr.lit 654729075)*A^2)

theorem eRad10m8_eq (u v z : ℝ) :
    eRad10m8.value u v z = radial10m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m8, radial10m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad10m10 : Expr := (Expr.lit 654729075)

theorem eRad10m10_eq (u v z : ℝ) :
    eRad10m10.value u v z = radial10m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad10m10, radial10m10, Expr.v_lit]
  ring

def eRad11m0 : Expr := (((-(Expr.lit 22708224))*A*P^5 + ((Expr.lit 61501440)*A^3*P^4 + (-(Expr.lit 46126080))*A^5*P^3)) + ((Expr.lit 14002560)*A^7*P^2 + ((-(Expr.lit 1847560))*A^9*P + (Expr.lit 88179)*A^11)))

theorem eRad11m0_eq (u v z : ℝ) :
    eRad11m0.value u v z = radial11m0 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m0, radial11m0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m2 : Expr := (((Expr.lit 184504320)*A*P^4 + (-(Expr.lit 461260800))*A^3*P^3) + ((Expr.lit 294053760)*A^5*P^2 + ((-(Expr.lit 66512160))*A^7*P + (Expr.lit 4849845)*A^9)))

theorem eRad11m2_eq (u v z : ℝ) :
    eRad11m2.value u v z = radial11m2 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m2, radial11m2, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m4 : Expr := (((-(Expr.lit 345945600))*A*P^3 + (Expr.lit 735134400)*A^3*P^2) + ((-(Expr.lit 349188840))*A^5*P + (Expr.lit 43648605)*A^7))

theorem eRad11m4_eq (u v z : ℝ) :
    eRad11m4.value u v z = radial11m4 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m4, radial11m4, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m6 : Expr := ((Expr.lit 2205403200)*A*P^2 + ((-(Expr.lit 3491888400))*A^3*P + (Expr.lit 916620705)*A^5))

theorem eRad11m6_eq (u v z : ℝ) :
    eRad11m6.value u v z = radial11m6 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m6, radial11m6, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m8 : Expr := ((-(Expr.lit 5237832600))*A*P + (Expr.lit 4583103525)*A^3)

theorem eRad11m8_eq (u v z : ℝ) :
    eRad11m8.value u v z = radial11m8 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m8, radial11m8, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  ring

def eRad11m10 : Expr := (Expr.lit 13749310575)*A

theorem eRad11m10_eq (u v z : ℝ) :
    eRad11m10.value u v z = radial11m10 (A.value u v z) (P.value u v z) := by
  simp only [eRad11m10, radial11m10, Expr.v_mul, Expr.v_lit]
  ring

end Exact
end T20.Separation
