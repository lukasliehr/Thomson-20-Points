import T20.GeometryValFraction
import T20.SepLegendreFamily
import T20.SepRootedForces
namespace T20.Inner
abbrev I := Fin 20
noncomputable abbrev Q (m : ℕ) (a b c : ℝ) := T20.Separation.tangentPower a b c m
end T20.Inner
namespace T20.Rank.Poly
noncomputable abbrev cheb (a : ℝ) (k : ℕ) := CAP.Wsos.tV a k
end T20.Rank.Poly
namespace T20.Rank.Zonal
def leg (m : Fin 18) := legendreBank ⟨m.val+1,by have h:=m.isLt; omega⟩
theorem leg_denom (k : Fin 18) : 0<(leg k).denominator :=
  let ⟨_,h⟩ := bank_valid ⟨k.val+1,by have h:=k.isLt; omega⟩
  h.1
end T20.Rank.Zonal
noncomputable section
namespace T20.Rank
open Finset
namespace Fraction
variable (x y z : ℝ)
def recQ (a b w : Fraction) : ℕ → Fraction × Fraction :=
  let t := w - a*b
  let u := (1-a*a)*(1-b*b)
  Nat.rec (motive := fun _ => Fraction × Fraction) (1, t)
    (fun _ p => (p.2, 2*t*p.2 - u*p.1))

theorem Qstep (m : ℕ) (a b w : ℝ) :
    Inner.Q (m+2) a b w = 2*(w-a*b)*Inner.Q (m+1) a b w -
      (1-a*a)*(1-b*b)*Inner.Q m a b w := by
  simp only [Inner.Q,Separation.tangentPower,TerminalRooted.circle,sq]
theorem recQ_val (a b w : Fraction) (m : ℕ) :
    val x y z (recQ a b w m).1 = Inner.Q m (val x y z a) (val x y z b) (val x y z w) ∧
    val x y z (recQ a b w m).2 = Inner.Q (m+1) (val x y z a) (val x y z b) (val x y z w) := by
  induction m with
  | zero => simp [recQ, one_val, sub_val, mul_val, Inner.Q,Separation.tangentPower,TerminalRooted.circle]
  | succ m ih =>
    exact ⟨ih.2, by
      rw [Qstep]
      simp only [show (recQ a b w (m+1)).2 = 2*(w-a*b)*(recQ a b w m).2 -
        (1-a*a)*(1-b*b)*(recQ a b w m).1 from rfl,
        sub_val, mul_val, one_val, two_val, ih.1, ih.2]⟩

def cheb (t : Fraction) : ℕ → Fraction × Fraction :=
  Nat.rec (motive := fun _ => Fraction × Fraction) (1,t)
    (fun _ p => (p.2, 2*t*p.2-p.1))

theorem cheb_val (t : Fraction) (m : ℕ) :
    val x y z (cheb t m).1 = Poly.cheb (val x y z t) m ∧
    val x y z (cheb t m).2 = Poly.cheb (val x y z t) (m+1) := by
  induction m with
  | zero => exact ⟨one_val x y z,rfl⟩
  | succ m ih =>
    exact ⟨ih.2, by
      change _ = CAP.Wsos.tV (val x y z t) (m+2)
      rw [CAP.Wsos.tV]
      simp only [show (cheb t (m+1)).2 = 2*t*(cheb t m).2 - (cheb t m).1 from rfl,
        sub_val, mul_val, two_val, ih.1, ih.2]⟩

theorem total_range (f : ℕ → Fraction) (n : ℕ) :
    val x y z (total f n) = ∑ k ∈ range n, val x y z (f k) := by
  induction n with
  | zero => simp [total,zero_val]
  | succ n ih =>
    rw [Finset.sum_range_succ, show total f (n+1) = total f n + f n from rfl, add_val, ih]

def harmonic (k : Fin 18) (t : Fraction) : Fraction :=
  (horner t (Zonal.leg k).num).divBy (Zonal.leg k).denominator

theorem harmonic_val (k : Fin 18) (t : Fraction) :
    val x y z (harmonic k t) = (Zonal.leg k).val (val x y z t) :=
  have h : 0 < (Zonal.leg k).denominator :=
    Zonal.leg_denom k
  by rw [harmonic, divBy_val _ _ _ _ h, horner_val, Zonal.Formula.val]

end Fraction
end T20.Rank
