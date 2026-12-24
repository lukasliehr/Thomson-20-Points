module

public import CAP.Interval.Series

/-!
# E6 and E11: constants, signs and chains of boxes for balls with flags (`Init` only)

The functions of this file serve statements that are compositions of the operations on balls with flags
(`fadd`, `fmul`, `finv`, `fsqrt`, `fser`, `serH`), without a program and its registers.

* `natB`, `ratB`, `piB`: the balls of a natural number, of a quotient of natural numbers and of `π`. The ball of
  `π` rests on twenty decimal digits, which a theorem of the library of Lean provides.
* `posB`, `negB`: a ball lies above, respectively below, zero.
* `chainB`: a list of boxes `(b, r)`, each of which passes a test, such that every box begins at or before the
  end of the box before it. Its result is the end of the last box. This is the certificate of a bisection: the
  list of the leaves, from the left to the right. A position is a natural number `c` and stands for
  `(c - B) / 2 ^ p`, like the midpoint of a ball.

The functions are bit-exact with `certgen/series.py`.
-/

@[expose] public section

namespace CAP.Interval

/-- The ball of the natural number `n`. -/
def natB (p B n : Nat) : Nat × Nat × Bool := (Nat.add B (Nat.shiftLeft n p), 0, true)

/-- The ball of the number `a / d` for `d ≥ 1`. -/
def ratB (p B a d : Nat) : Nat × Nat × Bool :=
  (Nat.add B (Nat.div (Nat.shiftLeft a p) d), 1, Nat.ble 1 d)

/-- The ball of `π`: `314159265358979323846 / 10 ^ 20 < π < 314159265358979323847 / 10 ^ 20`. -/
def piB (p B : Nat) : Nat × Nat × Bool :=
  (Nat.add B (Nat.div (Nat.shiftLeft 628318530717958647693 p) 200000000000000000000),
    Nat.add (Nat.div (Nat.shiftLeft 1 p) 200000000000000000000) 2, true)

/-- A ball that contains every number between `a / d` and `(a + 1) / d`, for `d ≥ 1`. -/
def hullB (p B a d : Nat) : Nat × Nat × Bool :=
  (Nat.add B (Nat.div (Nat.shiftLeft (Nat.succ (Nat.mul 2 a)) p) (Nat.mul 2 d)),
    Nat.add (Nat.div (Nat.shiftLeft 1 p) (Nat.mul 2 d)) 2, Nat.ble 1 d)

/-- The ball lies above zero. -/
def posB (B : Nat) (x : Nat × Nat × Bool) : Bool := x.2.2 && Nat.blt (Nat.add B x.2.1) x.1

/-- The ball lies below zero. -/
def negB (B : Nat) (x : Nat × Nat × Bool) : Bool := x.2.2 && Nat.blt (Nat.add x.1 x.2.1) B

/-- The boxes of the list pass the test `f`, and each begins at or before the end of the one before it, the first
one at or before `c`. The result is the end of the last box; it is `0` if a box fails. -/
noncomputable def chainB (f : Nat → Nat → Bool) : List (Nat × Nat) → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun c => c)
    (fun x _ ih c => Bool.rec (motive := fun _ => Nat) 0 (ih (Nat.add x.1 x.2))
      (Nat.ble x.1 (Nat.add c x.2) && f x.1 x.2))

/-- The boxes cover the positions from `lo` to `hi`, and every box passes the test `f`. -/
noncomputable def coverB (f : Nat → Nat → Bool) (boxes : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  Nat.blt lo hi && Nat.ble hi (chainB f boxes lo)

end CAP.Interval
