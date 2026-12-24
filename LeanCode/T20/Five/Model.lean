import T20.Five.Gram
import T20.GeometryDummyAccounts
import T20.GeometryValCurveLink
import T20.GeometryChebOuter

open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Five
open T20.Dummy
open Valence
structure Certificate where
  data : Valence.Data
  orders : ℕ
  ranks : ℕ
  zonal : ℕ
  height : ℕ
  reward : Case → ℚ
def cls (i : I) : Cl := if i=0 then 2 else if i.val≤5 then 0 else 1
def span (e : Cl) : Five.Span :=
  if e=0 then ⟨79000,99999⟩ else if e=1 then ⟨-100000,79000⟩ else ⟨-100000,77800⟩

def leg (k : ℕ) := Rank.Zonal.legendreBank ⟨(k+1)%25,Nat.mod_lt _ (by decide)⟩
theorem leg_one (k : ℕ) : (leg k).val 1=1 :=
  (Rank.Zonal.bank_value _ 1).symm.trans (Rank.Zonal.legendre_one _)
theorem leg_pos (k : ℕ) {X : Family} (hx : ∀ i,‖X i‖=1) (w : I→ℝ) :
    0≤∑ i,∑ j,w i*w j*(leg k).val (gram X i j) := by
  simpa only [leg,gram,←Rank.Zonal.bank_value] using
    Rank.Zonal.legendre_positive ⟨(k+1)%25,Nat.mod_lt _ (by decide)⟩ univ X hx w

namespace Certificate
variable (D : Certificate)
def h : ℝ := D.height/100000
def zone (a b : Cl) (t : ℝ) :=
  (∑ m : Fin D.zonal, ∑ r : Fin 3,D.data.zcol a m r*D.data.zcol b m r*(leg m).val t)+
   ((∑ m : Fin D.zonal,∑ r : Fin 3,D.data.zcol a m r^2)+(∑ m : Fin D.zonal,∑ r : Fin 3,D.data.zcol b m r^2))/40
def angular (a b c : Cl) (u v w : ℝ) :=
  ∑ m : Fin D.orders,∑ r : Fin D.ranks,D.data.amp a b m r u*D.data.amp a c m r v*Q m u v w
def extendedNorm (p : List ℤ) :=
  ∑ k : Fin p.length, |((p.getD k.val 0 : ℤ):ℝ)|/2^48*CAP.Wsos.tV (Valence.arg D.h) k.val
def absWeight (a b : Cl) := if b=2 then D.extendedNorm (D.data.directed a b) else Valence.norm1 (D.data.directed a b)
def force (a b c : Cl) (u v w : ℝ) := if a=2 ∨ c=2 then 0 else
  (w-u*v)*D.data.weight a b u*D.data.inv.approx v + D.data.inv.loss*D.absWeight a b
def term (a b c : Cl) (u v w : ℝ) := D.angular a b c u v w+D.force a b c u v w
def mixed (a b c : Cl) (u v w : ℝ) :=
  D.term a b c u v w + D.term a c b v u w + D.term b a c u w v +
  D.term b c a w u v + D.term c a b v w u + D.term c b a w v u
def basic (a b : Cl) (u : ℝ) := (if a=2 ∨ b=2 then 0 else (D.data.rad 2).approx u-(D.data.rad 2).loss)-
    D.angular a b b u u 1-D.angular b a a u u 1
def coeff (b c : Cl) : ℝ := (if c=0 then 19 else 0) - (5-(if b=0 then 1 else 0))
def extra (a : Cl) (u : ℝ) := D.data.extra a (100*u)
def share (a b c : Cl) (u : ℝ) :=
  if a=2 then (D.basic a b u - D.zone a b u - coeff b c * D.extra b u)/19
  else if c=2 then D.extra 2 u + D.zone 1 1 u - D.zone a b u
  else (D.basic a b u-D.extra 2 u-D.zone 1 1 u)/18
def constant (a b c : Cl) : ℝ := D.reward (cas a b c)
def slack (a b c : Cl) (u v w : ℝ) :=
  D.share a b c u+D.share a c b v+D.share b c a w-D.mixed a b c u v w-D.constant a b c
def Checked (a b c : Cl) := ∀ (u v w : V),‖u‖=1 → ‖v‖=1 → ‖w‖=1 →
    (span (Valence.edge a b)).contains ⟪u,v⟫ →
    (span (Valence.edge a c)).contains ⟪u,w⟫ →
    (span (Valence.edge b c)).contains ⟪v,w⟫ →
    0≤D.slack a b c ⟪u,v⟫ ⟪u,w⟫ ⟪v,w⟫
structure Valid : Prop where
  top : D.h=0.99999
  inv : ∀ t∈Set.Icc (-1:ℝ) 0.778, |D.data.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ D.data.inv.loss
  radial : ∀ t∈Set.Icc (-1:ℝ) 0.778, (D.data.rad 2).approx t-(D.data.rad 2).loss ≤
    (1-(1+t)*D.data.weight 1 1 t)*(Real.sqrt (2-2*t))⁻¹
  near : D.Checked 2 0 0
  across : D.Checked 2 0 1
  far : D.Checked 2 1 1
  ordinary : D.Checked 1 1 1
end Certificate
end T20.Five
