import T20.PairKernel
import CAP.Core.Force

namespace T20.Pair

def rawField (u w j : Nat) : Int := (((u >>> ((w+1)*j)) &&& ((1 <<< (w+1))-1) : Nat):Int) - (2^w:Int)

def dotRows (u w i j : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | n+1, r => rawField u w (20*r+i) * rawField u w (20*r+j) + dotRows u w i j n (r+1)

def pairGram (u w i j n first : Nat) : Int := dotRows u w i j n first * (2:Int)^(2*(15-w))

noncomputable def forceInt {α} (z : Int) (k : Int → α) : α :=
  match z with
  | .ofNat n => CAP.frcN n fun x => k (.ofNat x)
  | .negSucc n => CAP.frcN n fun x => k (.negSucc x)

theorem forceInt_eq {α} (z : Int) (k : Int → α) : forceInt z k = k z := by cases z <;> rfl

noncomputable def sixMask (n : Nat) (col : Array Nat) (s : Nat) (fee a b c d e f : Int) : Bool :=
  let t := 7*s
  let raw := 2^30*(col[t]!:Int) + a*(col[t+1]!:Int) + b*(col[t+2]!:Int) + c*(col[t+3]!:Int) + d*(col[t+4]!:Int) + e*(col[t+5]!:Int) + f*(col[t+6]!:Int)
  let corr := min 0 a + min 0 b + min 0 c + min 0 d + min 0 e + min 0 f
  let offset := (pivot:Int)-fee+corr-(bias:Int)*(2^30+a+b+c+d+e+f)
  (2^30+a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs+f.natAbs < 2^34) &&
    forceInt (raw+offset*(ones n:Int)) (maskOK n)

noncomputable def pairUnit (u w i j n : Nat) (cols : Array Nat) (s : Nat) (fee : Int) : Bool :=
  CAP.frcN u fun v => CAP.frcN w fun b => CAP.frcN s fun t => forceInt fee fun p =>
  forceInt (pairGram v b i j 9 0) fun g0 => forceInt (pairGram v b i j 3 9) fun g1 =>
  forceInt (pairGram v b i j 4 12) fun g2 => forceInt (pairGram v b i j 3 16) fun g3 =>
  forceInt (pairGram v b i j 2 19) fun g4 => forceInt (pairGram v b i j 4 21) fun g5 =>
  sixMask n cols t p g0 g1 g2 g3 g4 g5
end T20.Pair
