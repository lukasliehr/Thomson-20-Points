import CAP.Interval.BoxesSound
import Mathlib.Tactic.NormNum

/-! Certified point and interval arithmetic for the candidate computations (C01–C03). -/
namespace T20.Numeric
open CAP.Interval

abbrev precision : ℕ := 440
def offset : ℕ := 2^600
abbrev Ball := ℕ × ℕ × Bool

structure Value where
  ball : Ball
  real : ℝ
  sound : FEnc precision offset ball real

namespace Value

noncomputable def rat (a d : ℕ) : Value :=
  ⟨ratB precision offset a d, (a:ℝ)/d, ratB_sound precision offset a d⟩

noncomputable def nat (a : ℕ) : Value :=
  ⟨natB precision offset a, a, natB_sound precision offset a⟩

noncomputable def add (x y : Value) : Value :=
  ⟨fadd offset x.ball y.ball, x.real + y.real, fadd_sound x.sound y.sound⟩

noncomputable def sub (x y : Value) : Value :=
  ⟨fsub offset x.ball y.ball, x.real - y.real, fsub_sound x.sound y.sound⟩

noncomputable def mul (x y : Value) : Value :=
  ⟨fmul precision offset x.ball y.ball, x.real * y.real, fmul_sound x.sound y.sound⟩

noncomputable def inv (x : Value) : Value :=
  ⟨finv precision offset x.ball, x.real⁻¹, finv_sound x.sound⟩

noncomputable def sqrt (x : Value) : Value :=
  let t := Nat.sqrt ((x.ball.1 - offset) <<< precision)
  ⟨fsqrt precision offset x.ball t, Real.sqrt x.real, fsqrt_sound x.sound⟩

noncomputable def ltTest (a b : Value) : Bool := posB offset ((b.sub a).ball)

theorem lt_of_test (a b : Value) (h : a.ltTest b = true) : a.real < b.real :=
  sub_pos.mp (posB_sound ((b.sub a).sound) h)

end Value
end T20.Numeric
