-- Light-import copy of T20.Independent12.ExposedHead (no rank modules).
import T20.FaceFast.Replay
import T20.Independent12.Unrolled
namespace T20.Quick.Coeff
open T20 T20.FaceTile T20.FacePlan T20.Routing T20.FaceWide T20.FaceWide.Algebra
noncomputable section
set_option maxHeartbeats 23000
set_option maxRecDepth 140000
set_option Elab.async false
private theorem force {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

def muPack {α} (F : Face) (k : ℤ → ℤ → ℤ → α) :=
  Pair.forceInt (F.mu 0) fun m0 =>
  Pair.forceInt (F.mu 1) fun m1 =>
  Pair.forceInt (F.mu 2) fun m2 =>
  k m0 m1 m2

theorem muPack_eq {α} (F : Face) (k : ℤ → ℤ → ℤ → α) : muPack F k = k (F.mu 0) (F.mu 1) (F.mu 2) := by
  unfold muPack
  rw [Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq]

def laPack {α} (F : Face) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) :=
  Pair.forceInt (F.lam 0) fun l0 =>
  Pair.forceInt (F.lam 1) fun l1 =>
  Pair.forceInt (F.lam 2) fun l2 =>
  Pair.forceInt (F.lam 3) fun l3 =>
  Pair.forceInt (F.lam 4) fun l4 =>
  Pair.forceInt (F.lam 5) fun l5 =>
  Pair.forceInt (F.lam 6) fun l6 =>
  Pair.forceInt (F.lam 7) fun l7 =>
  Pair.forceInt (F.lam 8) fun l8 =>
  Pair.forceInt (F.lam 9) fun l9 =>
  Pair.forceInt (F.lam 10) fun l10 =>
  Pair.forceInt (F.lam 11) fun l11 =>
  k l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11

theorem laPack_eq {α} (F : Face) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) : laPack F k = k (F.lam 0) (F.lam 1) (F.lam 2) (F.lam 3) (F.lam 4) (F.lam 5) (F.lam 6) (F.lam 7) (F.lam 8) (F.lam 9) (F.lam 10) (F.lam 11) := by
  unfold laPack
  rw [Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq, Pair.forceInt_eq]

def forced {α} (F : Face) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) :=
  muPack F fun m0 m1 m2 =>
  laPack F fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 =>
  Pair.forceInt F.threshold fun b =>
    k m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b

theorem forced_eq {α} (F : Face) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) : forced F k = k (F.mu 0) (F.mu 1) (F.mu 2) (F.lam 0) (F.lam 1) (F.lam 2) (F.lam 3) (F.lam 4) (F.lam 5) (F.lam 6) (F.lam 7) (F.lam 8) (F.lam 9) (F.lam 10) (F.lam 11) F.threshold := by
  simp only [forced,muPack_eq,laPack_eq,Pair.forceInt_eq]

def guard (m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b : ℤ) :=
  Nat.ble b.natAbs (2^48) && (Nat.ble m0.natAbs (2^26) && Nat.ble m1.natAbs (2^26) && Nat.ble m2.natAbs (2^26)) &&
    (Nat.ble l0.natAbs (2^26) && Nat.ble l1.natAbs (2^26) && Nat.ble l2.natAbs (2^26) && Nat.ble l3.natAbs (2^26) && Nat.ble l4.natAbs (2^26) && Nat.ble l5.natAbs (2^26) && Nat.ble l6.natAbs (2^26) && Nat.ble l7.natAbs (2^26) && Nat.ble l8.natAbs (2^26) && Nat.ble l9.natAbs (2^26) && Nat.ble l10.natAbs (2^26) && Nat.ble l11.natAbs (2^26))


def angles (t : Kernel.Table) (m0 m1 m2 : ℤ) := (FaceGuarded.product m0 (if 0 < m0 then t 0 else t 3) + FaceGuarded.product m1 (if 0 < m1 then t 1 else t 4) + FaceGuarded.product m2 (if 0 < m2 then t 2 else t 5))
def lambdaSum (t : Kernel.Table) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : ℤ) := (FaceGuarded.product l0 (t 6) + FaceGuarded.product l1 (t 7) + FaceGuarded.product l2 (t 8) + FaceGuarded.product l3 (t 9) + FaceGuarded.product l4 (t 10) + FaceGuarded.product l5 (t 11) + FaceGuarded.product l6 (t 12) + FaceGuarded.product l7 (t 13) + FaceGuarded.product l8 (t 14) + FaceGuarded.product l9 (t 15) + FaceGuarded.product l10 (t 16) + FaceGuarded.product l11 (t 17))

theorem angle_eq (F : Face) (t : Kernel.Table) :
    angles t (F.mu 0) (F.mu 1) (F.mu 2) =
    Fast.three (fun a => FaceGuarded.product (F.mu a) (if 0 < F.mu a then t ⟨a.val,by omega⟩ else t ⟨3+a.val,by omega⟩)) := by
  rfl
theorem lambda_eq (F : Face) (t : Kernel.Table) :
    lambdaSum t (F.lam 0) (F.lam 1) (F.lam 2) (F.lam 3) (F.lam 4) (F.lam 5) (F.lam 6) (F.lam 7) (F.lam 8) (F.lam 9) (F.lam 10) (F.lam 11) =
    Fast.twelve (fun j => FaceGuarded.product (F.lam j) (t ⟨6+j.val,by omega⟩)) := by
  rfl
theorem staticFrame (F : Face) (ls : Axis → ℕ) :
    Fast.small F ls = (guard (F.mu 0) (F.mu 1) (F.mu 2) (F.lam 0) (F.lam 1) (F.lam 2) (F.lam 3) (F.lam 4) (F.lam 5) (F.lam 6) (F.lam 7) (F.lam 8) (F.lam 9) (F.lam 10) (F.lam 11) F.threshold && Fast.m3 (fun a => Fast.goodRow (ls a))) := by
  rfl

def scalar (m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b : ℤ) (ls : Axis → Nat) (t : Kernel.Table) (gs : List FaceTile.Group) :=
  Fast.m3 (fun a => Fast.goodRow (ls a)) && CAP.Enum.allList validGroup gs &&
  let w := Fast.total (Fast.stripe ls 0 false) (Fast.stripe ls 1 false) (Fast.stripe ls 2 false)
    (Fast.stripe ls 0 true) (Fast.stripe ls 1 true) (Fast.stripe ls 2 true) (b*unit)
  let z := 16384*w + angles t m0 m1 m2 + lambdaSum t l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
  CAP.Enum.allList (fun g : FaceTile.Group => g.mask < 2^(FaceWide.Algebra.step-88) &&
      checkWord (2^88*Kernel.bigUnit+(g.den:ℤ)*z-FaceGuarded.product g.num (t 18)) (repeated g.mask)) gs

theorem scalar_eq (F : Face) (h : guard (F.mu 0) (F.mu 1) (F.mu 2) (F.lam 0) (F.lam 1) (F.lam 2) (F.lam 3) (F.lam 4) (F.lam 5) (F.lam 6) (F.lam 7) (F.lam 8) (F.lam 9) (F.lam 10) (F.lam 11) F.threshold = true) :
    scalar (F.mu 0) (F.mu 1) (F.mu 2) (F.lam 0) (F.lam 1) (F.lam 2) (F.lam 3) (F.lam 4) (F.lam 5) (F.lam 6) (F.lam 7) (F.lam 8) (F.lam 9) (F.lam 10) (F.lam 11) F.threshold = Fast.calculate F := by
  funext ls t gs
  simp only [Fast.calculate,staticFrame,h,Bool.true_and,scalar,angle_eq,lambda_eq]

#print axioms scalar_eq
end
end T20.Quick.Coeff
