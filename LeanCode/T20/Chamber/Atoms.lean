import T20.TerminalMinorant
import T20.TerminalChebyshev
import CAPNumeral.Hex

namespace T20.Chamber.Price
noncomputable section

structure Single where
  data : TerminalMinorant.Row
  cert : Marked.PosCert
  error : ℤ
  ordered : data.lo < data.hi
  loss : data.loss = (error:ℚ)/10^24
  checked : TerminalMinorant.OK data cert

structure Triple where
  data : TerminalChebyshev.Row
  lower : ℤ
  positive : 0 < data.denominator
  checked : lower * (data.denominator:ℤ) ≤
    (data.constant - TerminalChebyshev.mass data.width data.size data.coefficients)*10^24

def Single.inside (a : Single) (t : ℝ) := t ∈ Set.Icc (a.data.lo:ℝ) (a.data.hi:ℝ)
def Single.arg (a : Single) (t : ℝ) :=
  (2*t-(a.data.lo:ℝ)-a.data.hi)/((a.data.hi:ℝ)-a.data.lo)

theorem Single.normalized {a : Single} {t : ℝ} (inside : a.inside t) :
    a.arg t ∈ Set.Icc (-1:ℝ) 1 := by
  have h : (a.data.lo:ℝ)<a.data.hi := Rat.cast_lt.mpr a.ordered
  unfold arg
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith only [inside.1]),
    (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith only [inside.2])⟩

theorem Single.price {a : Single} {t : ℝ} (h : a.inside t) :
    Marked.ev (a.arg t) a.data.K - (a.error:ℝ)/10^24 ≤ (Real.sqrt (2-2*t))⁻¹ := by
  have ok := TerminalMinorant.pair_lower a.data a.cert a.checked t h
  rw [a.loss] at ok
  simpa only [TerminalMinorant.price,Single.arg,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] using ok

theorem Triple.bound (a : Triple) {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    (a.lower:ℝ)/10^24 ≤ a.data.eval x y z :=
  TerminalChebyshev.bound_sound a.data a.lower a.positive a.checked hx hy hz

#print axioms Single.price
#print axioms Triple.bound
end
end T20.Chamber.Price
