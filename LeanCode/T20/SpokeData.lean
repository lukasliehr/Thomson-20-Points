import T20.GeometryValTotals
import T20.HullSpokeTrial
noncomputable section
namespace T20.Rank.Zonal
def wheelLeg (m : Fin 20) := legendreBank ⟨m.val+1,by have := m.isLt; omega⟩
theorem wheel_one (i : Fin 20) : (wheelLeg i).val 1=1 :=
  (bank_value ⟨i.val+1,by have := i.isLt; omega⟩ 1).symm.trans (legendre_one _)
theorem wheel_psd (i : Fin 20) {Y : Config} (ha : admissible Y) :
    Separation.PosKernel (fun j k => (wheelLeg i).val (Separation.gram Y j k)) := by
  intro w
  simpa only [wheelLeg,Separation.gram,←bank_value] using
    (legendre_positive ⟨i.val+1,by have := i.isLt; omega⟩ Finset.univ Y ha.2 w)
end T20.Rank.Zonal
namespace T20.Spoke
open T20.Valence T20.Inner Rank Curves T20.Separation Finset
-- The coordinate endpoints for the spoke transfer are stored in ten-thousandths.
structure Data where
  d : ℕ
  c : Case → ℕ
  spans : Cl → Bern.Span
  rad : Cl → Curve
  inv : Curve
  poleBank : List (List dirList) × List (List dirList)
  otherBank : List (List dirList) × List (List dirList)
  zoneBank : List (List dirList)
  poleA : dirList
  poleB : dirList
  toward : dirList
  sideways : dirList
  transfer : Cl → dirList

namespace Data
variable (D : Data)

def column (a b : Cl) (m r : ℕ) : dirList :=
  let q := if a = 2 then
    if b = 0 then D.poleBank.2 else D.poleBank.1
  else if b = 2 then D.otherBank.2 else D.otherBank.1
  (q.getD m []).getD r []

def zraw (a : Cl) (m r : ℕ) := ((D.zoneBank.getD m []).getD a.val []).getD r 0
def zcol (a : Cl) (m r : ℕ) : ℝ := (D.zraw a m r : ℝ) / 2^48

def zval (a b : Cl) (t : ℝ) :=
  ∑ m : Fin 20, ∑ r : Fin 3,
    D.zcol a m r * D.zcol b m r * (Zonal.wheelLeg m).val t

def trace (a : Cl) := ∑ m : Fin 20, ∑ r : Fin 3, D.zcol a m r ^ 2
def zone (a b : Cl) (t : ℝ) := D.zval a b t + (D.trace a + D.trace b)/38

def amp (a b : Cl) (m r : ℕ) (u : ℝ) := scaled (D.column a b m r) (arg u)

def angular (a b c : Cl) (u v w : ℝ) : ℝ :=
  ∑ m : Fin 13, ∑ r : Fin 15, D.amp a b m r u * D.amp a c m r v * Q m u v w

def directed (a b : Cl) : dirList :=
  if a = 2 then if b = 0 then D.poleA else D.poleB
  else if b = 2 then D.toward else D.sideways

def weight (a b : Cl) (u : ℝ) := scaled (D.directed a b) (arg u)

def force (a b : Cl) (u v w : ℝ) :=
  (w-u*v) * D.weight a b u * D.inv.approx v + D.inv.loss * norm1 (D.directed a b)

def term (a b c : Cl) (u v w : ℝ) := D.angular a b c u v w + D.force a b u v w

def mixed (a b c : Cl) (u v w : ℝ) :=
  D.term a b c u v w + D.term a c b v u w +
  D.term b a c u w v + D.term b c a w u v +
  D.term c a b v w u + D.term c b a w v u

def basic (a b : Cl) (u : ℝ) :=
  (D.rad (edge a b)).approx u - (D.rad (edge a b)).loss -
  D.angular a b b u u 1 - D.angular b a a u u 1

def extra (e : Cl) (u : ℝ) :=
  scaled (D.transfer e) (2 * (D.spans e).coord (10*u) - 1)

def coeff (b c : Cl) : ℝ :=
  (if c = 0 then 18 else 0) - ((D.d:ℝ) - (if b = 0 then 1 else 0))

def share (a b c : Cl) (u : ℝ) :=
  if a = 2 then (D.basic a b u - D.zone a b u - D.coeff b c * D.extra b u) / 18
  else if c = 2 then D.extra 2 u + D.zone 1 1 u - D.zone a b u
  else (D.basic a b u - D.extra 2 u - D.zone 1 1 u) / 17

def constant (a b c : Cl) := (D.c (cas a b c) : ℝ) / 2^48

def slack (a b c : Cl) (u v w : ℝ) :=
  D.share a b c u + D.share a c b v + D.share b c a w -
  D.mixed a b c u v w - D.constant a b c

structure Valid : Prop where
  inv : ∀ t ∈ Set.Icc (-1:ℝ) 0.778, |D.inv.approx t - (Real.sqrt (2-2*t))⁻¹^3| ≤ D.inv.loss
  radial : ∀ a b : Cl, ¬(a=2 ∧ b=2) → ∀ t ∈ Set.Icc (-1:ℝ) 0.778,
    (D.rad (edge a b)).approx t - (D.rad (edge a b)).loss ≤
      (1 - (1+t)*(D.weight a b t + D.weight b a t)/2) * (Real.sqrt (2-2*t))⁻¹
end Data
end T20.Spoke
