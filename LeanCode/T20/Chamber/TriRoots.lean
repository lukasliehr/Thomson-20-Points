import T20.Chamber.TriExpr
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val circ circ_val)
open Finset CaseGeometry TerminalChebyshev
noncomputable section

theorem circle_symm (x y z : ℝ) (n : ℕ) :
    TerminalRooted.circle x y z n = TerminalRooted.circle y x z n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [TerminalRooted.circle,mul_comm]
  | more n h₀ h₁ =>
    simp only [TerminalRooted.circle,h₀,h₁]
    ring

theorem flip (F : Factors) (Y : Config) (i j k : Label) :
    F.root Y (i,j,k) = F.root Y (i,k,j) := by
  simp only [Factors.root]
  refine sum_congr rfl fun n _ => sum_congr rfl fun c _ => ?_
  rw [circle_symm,show product Y j k=product Y k j from real_inner_comm ..,
      mul_comm (F.column i n c j) (F.column i n c k)]

theorem root_at {D : Matrices} {B : Bank} (h : B.Valid D)
    (W : Certificate) (Y : Config) (t : T) {i j k : Label} (ij : i≠j) (ik : i≠k)
    (a b c : A) (ha : arg W Y t a = Matrices.axis W Y i j)
    (hb : arg W Y t b = Matrices.axis W Y i k)
    (ua : value W Y t (U W t a)=product Y i j)
    (ub : value W Y t (U W t b)=product Y i k)
    (uc : value W Y t (U W t c)=product Y j k) :
    value W Y t (rooted W B t i j k a b c) = (D.factors W Y).root Y (i,j,k) := by
  simp only [value,rooted,sigma_val,R.val_mul,circ_val,Factors.root,Matrices.factors]
  refine sum_congr rfl fun n _ => ?_
  have betaEq := beta_at W Y B t i j k n a b
  unfold value at betaEq ua ub uc
  rw [betaEq,ha,hb,ua,ub,uc,Bank.real_value h,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp only [Matrices.atRoot,if_neg ij,if_neg ik,Inner.Q,Separation.tangentPower]

def before (W : Certificate) (D : Matrices) (B : Bank) (t : T) :=
  payment D t 0 (w t) + payment D t 1 (v t) + payment D t 2 (u t) -
    R.nat 2*(rooted W B t (u t) (v t) (w t) 0 1 2 +
      rooted W B t (v t) (u t) (w t) 0 2 1 +
      rooted W B t (w t) (u t) (v t) 1 2 0)

theorem before_value {D : Matrices} {B : Bank} (h : B.Valid D)
    (W : Certificate) (Y : Config) (t : T) :
    value W Y t (before W D B t) = (D.factors W Y).three Y t := by
  have a := uv t
  have b := uw t
  have c := vw t
  have x0 : arg W Y t 0 = Matrices.axis W Y (u t) (v t) := argument W Y a
  have x1 : arg W Y t 1 = Matrices.axis W Y (u t) (w t) := argument W Y b
  have x2 : arg W Y t 2 = Matrices.axis W Y (v t) (w t) := argument W Y c
  have r0 := root_at h W Y t a.ne b.ne 0 1 2 x0 x1 (t0 ..) (t1 ..) (t2 ..)
  have r1 := root_at h W Y t a.ne' c.ne 0 2 1 (x0.trans (argument_flip ..)) x2
    ((t0 W Y t).trans (real_inner_comm ..)) (t2 ..) (t1 ..)
  have r2 := root_at h W Y t b.ne' c.ne' 1 2 0 (x1.trans (argument_flip ..)) (x2.trans (argument_flip ..))
    ((t1 W Y t).trans (real_inner_comm ..)) ((t2 W Y t).trans (real_inner_comm ..)) (t0 ..)
  have p0 := payment_at W D Y t 0 a b.ne' c.ne' rfl
  have p1 := payment_at W D Y t 1 b a.ne' c.ne rfl
  have p2 := payment_at W D Y t 2 c a.ne b.ne rfl
  unfold value at p0 p1 p2 r0 r1 r2 ⊢
  rw [before,R.val_sub,R.val_add,R.val_add,R.val_mul,R.val_add,R.val_add,
      p0,p1,p2,r0,r1,r2,R.val_nat,Nat.cast_ofNat]
  set F := D.factors W Y
  change _ = (∑ k : Fin 6,let z := Octa.Order.distinct (u t) (v t) (w t) k; F.sh z.1 z.2.1 z.2.2) -
    ∑ k : Fin 6,F.root Y (Octa.Order.distinct (u t) (v t) (w t) k)
  simp only [Fin.sum_univ_six,Octa.Order.distinct]
  simp [Factors.sh,a,b,c,a.ne,b.ne,c.ne,a.ne',b.ne',c.ne',a.not_gt,b.not_gt,c.not_gt,
    ←flip F Y (u t) (v t) (w t),←flip F Y (v t) (u t) (w t),←flip F Y (w t) (u t) (v t)]
  ring

#print axioms before_value
end
end T20.Chamber.Price.Tri
