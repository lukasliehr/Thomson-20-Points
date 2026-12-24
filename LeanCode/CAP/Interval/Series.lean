module

public import CAP.Interval.Kernel

/-!
# E6, interval arithmetic: entire functions by their power series (`Init` only)

**Statement.** For natural numbers `α, β ≥ 1` let

  `F(x) = ∑ i, (-1) ^ i * x ^ (2 * i) / ∏ j < i, (2 * j + α) * (2 * j + β)`.

This is `cos x` for `(α, β) = (1, 2)`, `sinc x = sin x / x` for `(2, 3)`, and for `(2, 2 ν + 2)` the function with
`J_ν(x) = (x / 2) ^ ν / ν! * F(x)` for the Bessel function `J_ν`. If `x` lies in a ball, then `F(x)` lies in the
ball that the functions of this file return.

**The partial sum is exact.** `serGo` evaluates the partial sum with `N + 1` terms at a dyadic point `μ` by
Horner's rule with natural numbers, without rounding: with `s = 2 ^ (2 p)`, `y = (μ 2 ^ p) ^ 2` and the triple
`(P, Q, D)` for the number `(P - Q) / D`, one step is

  `h ↦ 1 - y / (s k) * h`,  `(P, Q, D) ↦ (s k D + y Q, y P, s k D)`,

for the denominator `k = (2 i + α) (2 i + β)` of the step. A step costs three products of long numbers. The
kernel divides once, at the end.

**Two forms.**

* `serB`: the partial sum at the midpoint of the ball. The radius consists of `L r` for a Lipschitz constant `L`
  of `F` and the radius `r` of the argument, of twice the first omitted term, and of `3` for the two quotients.
  The first omitted term bounds half of the tail if `2 μ ^ 2 ≤ (2 N + 2 + α) (2 N + 2 + β)`, which is a test.
  This form is for `cos` and `sinc`, which have the Lipschitz constant `1`.
* `serH`: Horner's rule with balls, for a function without a known Lipschitz constant. It needs no property of
  `F` beyond its series, and it costs a product of balls for every step.

The functions are bit-exact with `certgen/series.py`, which was written first.
-/

@[expose] public section

namespace CAP.Interval

/-- The denominator `(2 i + α) (2 i + β)` of the step `i`. -/
def serK (α β i : Nat) : Nat := Nat.mul (Nat.add (Nat.mul 2 i) α) (Nat.add (Nat.mul 2 i) β)

/-- Horner's rule with natural numbers: the triple `(P, Q, D)` after `c` steps that begin with the denominator of
the step `off`; the number `(P - Q) / D` is the partial sum with `c + 1` terms of the series whose denominators
are those of the steps `off, off + 1, …`, at the point with the square `y / s`. -/
noncomputable def serGo (s y α β : Nat) : Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat × Nat × Nat) (fun _ => (1, 0, 1))
    (fun _ ih off =>
      (Nat.add (Nat.mul (Nat.mul s (serK α β off)) (ih (Nat.succ off)).2.2) (Nat.mul y (ih (Nat.succ off)).2.1),
        Nat.mul y (ih (Nat.succ off)).1,
        Nat.mul (Nat.mul s (serK α β off)) (ih (Nat.succ off)).2.2))

/-- The last part of `serB`: `y` is the square of the midpoint in units of `2 ^ (-2 p)`, `s = 2 ^ (2 p)`, and `g`
is the triple of the partial sum. -/
noncomputable def serB3 (p B α β L N r y s : Nat) (g : Nat × Nat × Nat) : Nat × Nat × Bool :=
  (Nat.sub (Nat.add B (Nat.div (Nat.shiftLeft g.1 p) g.2.2)) (Nat.div (Nat.shiftLeft g.2.1 p) g.2.2),
    Nat.add (Nat.add (Nat.mul L r)
      (Nat.div (Nat.shiftLeft (Nat.mul 2 (Nat.pow y (Nat.succ N))) p) (Nat.mul (Nat.mul g.2.2 s) (serK α β N)))) 3,
    Nat.ble (Nat.div (Nat.shiftLeft g.2.1 p) g.2.2) (Nat.add B (Nat.div (Nat.shiftLeft g.1 p) g.2.2)) &&
      Nat.ble (Nat.mul 2 y) (Nat.mul s (serK α β (Nat.succ N))))

/-- The second part of `serB`. A value that several places use is an argument: the kernel computes it once. -/
noncomputable def serB2 (p B α β L N r y s : Nat) : Nat × Nat × Bool :=
  serB3 p B α β L N r y s (serGo s y α β N 0)

/-- The ball of `F(x)` for `x` in the ball `(b, r)`: the partial sum with `N + 1` terms at the midpoint, a
Lipschitz constant `L` of `F` for the radius, and the tail. The flag holds if the midpoint of the result is at
least `-B` and if `2 μ ^ 2 ≤ (2 N + 2 + α) (2 N + 2 + β)` for the midpoint `μ` of the argument. -/
noncomputable def serB (p B α β L N b r : Nat) : Nat × Nat × Bool :=
  serB2 p B α β L N r
    (Nat.mul (Nat.add (Nat.sub b B) (Nat.sub B b)) (Nat.add (Nat.sub b B) (Nat.sub B b)))
    (Nat.shiftLeft 1 (Nat.mul 2 p))

/-- The same for a ball with a flag. -/
noncomputable def fser (p B α β L N : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool :=
  withFlag (serB p B α β L N x.1 x.2.1) x.2.2

/-- The cosine of a ball, with `N + 1` terms of its series. -/
noncomputable def fcos (p B N : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool := fser p B 1 2 1 N x

/-- The function `sinc` of a ball, with `N + 1` terms of its series. -/
noncomputable def fsinc (p B N : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool := fser p B 2 3 1 N x

/-- The number of the terms of a series for the ball `x`, from the largest absolute value `a 2 ^ (-p)` of the
ball: the four bytes of `T` are the numbers for `a ≤ 2 ^ (p - 3)`, `a ≤ 2 ^ p`, `a ≤ 3 · 2 ^ p` and for larger
`a`. Fewer terms suffice for a small argument, and the radius of the result accounts for the terms that are
omitted, whatever their number. -/
noncomputable def serN (p B T : Nat) (x : Nat × Nat × Bool) : Nat :=
  (fun a => Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (Nat.land (Nat.shiftRight T 24) 255)
        (Nat.land (Nat.shiftRight T 16) 255) (Nat.ble a (Nat.mul 3 (Nat.shiftLeft 1 p))))
      (Nat.land (Nat.shiftRight T 8) 255) (Nat.ble a (Nat.shiftLeft 1 p)))
    (Nat.land T 255) (Nat.ble a (Nat.shiftLeft 1 (Nat.sub p 3))))
    (Nat.add (Nat.add (Nat.sub x.1 B) (Nat.sub B x.1)) x.2.1)

/-- The cosine of a ball, with the number of terms that `T` gives for the ball. -/
noncomputable def fcosA (p B T : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool := fcos p B (serN p B T x) x

/-- The function `sinc` of a ball, with the number of terms that `T` gives for the ball. -/
noncomputable def fsincA (p B T : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool := fsinc p B (serN p B T x) x

/-- The sine of a ball: `sin x = x sinc x`. -/
noncomputable def fsinA (p B T : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool := fmul p B x (fsincA p B T x)

/-! ## Horner's rule with balls -/

/-- The quotient of a ball by a natural number `k ≥ 1`. -/
def divnB (B b r k : Nat) : Nat × Nat × Bool :=
  (Nat.sub (Nat.add B (Nat.div (Nat.sub b B) k)) (Nat.div (Nat.sub B b) k), Nat.add (Nat.div r k) 2,
    Nat.ble 1 k && Nat.ble (Nat.div (Nat.sub B b) k) (Nat.add B (Nat.div (Nat.sub b B) k)))

/-- The quotient of a ball with a flag by a natural number. -/
def fdivn (B : Nat) (x : Nat × Nat × Bool) (k : Nat) : Nat × Nat × Bool :=
  withFlag (divnB B x.1 x.2.1 k) x.2.2

/-- Horner's rule with balls: `c` steps that begin with the denominator of the step `off`, for the ball `y` of
the square of the argument. -/
noncomputable def serHGo (p B α β : Nat) (y : Nat × Nat × Bool) : Nat → Nat → Nat × Nat × Bool :=
  Nat.rec (motive := fun _ => Nat → Nat × Nat × Bool) (fun _ => (Nat.add B (Nat.shiftLeft 1 p), 0, true))
    (fun _ ih off =>
      fsub B (Nat.add B (Nat.shiftLeft 1 p), 0, true) (fdivn B (fmul p B y (ih (Nat.succ off))) (serK α β off)))

/-- The last part of `serH`: `y` is the square of the largest absolute value of the ball in units of `2 ^ (-p)`,
`s = 2 ^ (2 p)`, and `D` is the product of the denominators of the partial sum, times `s ^ N`. -/
noncomputable def serH2 (p B α β N : Nat) (x : Nat × Nat × Bool) (y s D : Nat) : Nat × Nat × Bool :=
  withFlag
    (fadd B (serHGo p B α β (fmul p B x x) N 0)
      (B, Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 2 (Nat.pow y (Nat.succ N))) p) (Nat.mul (Nat.mul D s) (serK α β N))) 1,
        true))
    (x.2.2 && Nat.ble (Nat.mul 2 y) (Nat.mul s (serK α β (Nat.succ N))))

/-- The ball of `F(x)` for `x` in the ball `x`, by Horner's rule with balls for the partial sum with `N + 1`
terms. The tail is bounded at the largest absolute value `X` of the ball: the flag asks for
`2 X ^ 2 ≤ (2 N + 2 + α) (2 N + 2 + β)`. -/
noncomputable def serH (p B α β N : Nat) (x : Nat × Nat × Bool) : Nat × Nat × Bool :=
  serH2 p B α β N x
    (Nat.mul (Nat.add (Nat.add (Nat.sub x.1 B) (Nat.sub B x.1)) x.2.1)
      (Nat.add (Nat.add (Nat.sub x.1 B) (Nat.sub B x.1)) x.2.1))
    (Nat.shiftLeft 1 (Nat.mul 2 p))
    (serGo (Nat.shiftLeft 1 (Nat.mul 2 p)) 0 α β N 0).2.2

end CAP.Interval
