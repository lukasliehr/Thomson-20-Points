import T20.Independent12.LineGate
/-! Line control with the eleven coefficients passed on directly.

`Aligned.bind` builds them as a `![…]` vector, and every later read walks that
list again.  Here each coefficient is computed once and handed to the check;
edge values are named by their edge number, so both faces of an edge share them. -/
namespace T20.Quick.Lines
open T20 T20.FaceTile T20.Routing T20.FaceBanks T20.FaceBanks.Scatter T20.FaceBanks.Vectors
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 80000
set_option Elab.async false
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

def coefs {α} (s : Seed) (root d : Nat) (f : Fin 36) (a : Axis) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) : α :=
  CAP.frcN (pairId s f a) fun pair =>
  CAP.frcN (Pair.firstLabel pair) fun i =>
  CAP.frcN (Pair.secondLabel pair) fun j =>
  CAP.frcN (edgeId s f a) fun e =>
  CAP.frcN (sign s f a) fun sg =>
  Pair.forceInt (2^28) fun z0 =>
  Pair.forceInt (FaceQueue.Prices.grad root d i j 9 0) fun z1 =>
  Pair.forceInt (FaceQueue.Prices.grad root d i j 3 9) fun z2 =>
  Pair.forceInt (FaceQueue.Prices.grad root d i j 4 12) fun z3 =>
  Pair.forceInt (FaceQueue.Prices.grad root d i j 3 16) fun z4 =>
  Pair.forceInt (FaceQueue.Prices.grad root d i j 2 19) fun z5 =>
  Pair.forceInt (FaceQueue.Prices.grad root d i j 4 21) fun z6 =>
  Pair.forceInt ((if sg=0 then -1 else 1)*weight s (520+4*e+7-7)) fun z7 =>
  Pair.forceInt ((if sg=0 then -1 else 1)*weight s (520+4*e+8-7)) fun z8 =>
  Pair.forceInt ((if sg=0 then -1 else 1)*weight s (520+4*e+9-7)) fun z9 =>
  Pair.forceInt ((if sg=0 then -1 else 1)*weight s (520+4*e+10-7)) fun z10 =>
  k z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10

theorem coefs_eq {α} (s : Seed) (f : Fin 36) (a : Axis) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) :
    coefs s (s.root >>> 16) (seedDegree s) f a k = Aligned.bind s f a (fun v => use11 v k) := by
  simp only [coefs,Aligned.bind,use11_eq,frcE,Pair.forceInt_eq]
  rfl

def bottom (p : FaceSparse.Page) (i : Nat) :=
  let s := FaceSparse.seed p i
  CAP.frcN s.root fun u => CAP.frcN s.topology fun mesh => CAP.frcN (FaceSparse.leafLines p i) fun lines =>
  let actual := {s with root:=u,topology:=mesh}
  CAP.frcN (actual.root >>> 16) fun root => CAP.frcN (seedDegree actual) fun deg =>
  FaceEnum.all (fun f : Fin 36 => FaceEnum.all (fun a : Axis =>
    coefs actual root deg f a fun z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 =>
    FaceEnum.all (fun d : Fin 4 => if FacePlan.depthFor s.grid<d.val then true else
      let n := 8 <<< d.val
      CAP.frcN (bytes lines (16*Sliced.arm actual f a n) (16*n)) (fun raw => vectorTry d z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 raw))))

theorem bottom_eq (p i) : bottom p i = Vectors.bottom p i := by
  simp only [bottom,Vectors.bottom,frcE,coefs_eq]

theorem pass (p : FaceSparse.Page) (start size : Nat)
    (h : CAP.Enum.allBelow (fun j => bottom p (start+j)) size = true) :
    CAP.Enum.allBelow (fun j => Scatter.leaf p (start+j)) size = true := by
  apply Vectors.pass
  simpa only [bottom_eq] using h
#print axioms pass
end
end T20.Quick.Lines
