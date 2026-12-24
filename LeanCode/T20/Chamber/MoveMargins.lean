import T20.Chamber.PairCeiling
import T20.Rank.Margins
namespace T20.Chamber.Move
open Finset CaseGeometry FaceBinning
noncomputable section

abbrev Id := Fin 263
def kind (r : Id) : Row := if r.val<174 then 0 else 1
def step (r : Id) := if r.val<174 then r.val else r.val-174

def identifying (r : Row) (n : ℕ) : Id :=
  Fin.ofNat 263 (if r=0 then n else n+174)

theorem within : ∀ r : Id,step r < count (kind r) := by decide +kernel

theorem lookup (r : Row) (n : ℕ) (h : n<count r) :
    kind (identifying r n) = r ∧ step (identifying r n) = n := by
  fin_cases r
  · change n < 174 at h
    change kind (identifying 0 n) = 0 ∧ step (identifying 0 n) = n
    have e : (identifying 0 n).val = n := Nat.mod_eq_of_lt (by omega : n<263)
    simp only [and_self,kind,step,e,h,if_true]
  · change n < 89 at h
    change kind (identifying 1 n) = 1 ∧ step (identifying 1 n) = n
    have e : (identifying 1 n).val = n+174 := Nat.mod_eq_of_lt (by omega : n+174<263)
    simp only [and_self,kind,step,e,if_neg (by omega : ¬n+174<174),Nat.add_sub_cancel]

def firstRows := fileSlice% "work/chamber/move/34744.bin" 0 469800
def lastRows := fileSlice% "work/chamber/move/47496.bin" 0 240300
def input (r : Id) := Routing.bytes (if kind r=0 then firstRows else lastRows) (2700*step r) 2700
def matrixFor (r : Id) := (record (kind r) (step r)).payload
def entryDomain (r : Id) := Routing.bytes (input r) 0 108
def pricesFor (r : Id) := Routing.bytes (input r) 108 2280
def marginFor (r : Id) := Routing.bytes (input r) 2388 312

def marginWord (r : Id) (j : Nat) := FacePilot.signed (marginFor r) 64 j
def matrixWord (r : Id) (i : Nat) := FacePilot.signed (matrixFor r) 32 i
def marginsPass (r : Id) := CAP.frcN (matrixFor r) fun x => CAP.frcN (pricesFor r) fun p =>
  CAP.frcN (marginFor r) fun z =>
    let read := FacePilot.signed z 64
    let X := FacePilot.signed x 32
    read 36 == -(FacePilot.total (fun k => X k*X k) 500)/64 &&
    read 37 == -(FacePilot.total (fun i => FaceLeaf0.angleCost (X (500+i))) 20) &&
    read 36+read 37+FacePilot.total (Rank.fee p) 190+FacePilot.total read 36 == read 38 &&
    150881568334*2^36 < read 38*10^9
private theorem force_nat {α} (z : ℕ) (k : Nat → α) : CAP.frcN z k=k z := rfl
private theorem sum_eq (f : Nat → ℤ) (n : Nat) : FacePilot.total f n = ∑ i ∈ range n,f i := by
  induction n with | zero => simp [FacePilot.total] | succ n ih => rw [FacePilot.total,ih,sum_range_succ]

theorem strict_margin (r : Id) (ok : marginsPass r=true) :
    150881568334/(10:ℝ)^9 <
      (-(∑ k ∈ range 500,(matrixWord r k:ℝ)^2)/64 -
        (∑ i ∈ range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048) +
        (∑ h ∈ range 190,(Rank.fee (pricesFor r) h:ℝ)) + (∑ f ∈ range 36,(marginWord r f:ℝ)))/2^36 := by
  simp only [marginsPass,force_nat,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tr,ang⟩,total⟩,paid⟩ := ok
  change marginWord r 36= -FacePilot.total (fun k => matrixWord r k*matrixWord r k) 500/64 at tr
  change marginWord r 37= -FacePilot.total (fun i => FaceLeaf0.angleCost (matrixWord r (500+i))) 20 at ang
  change marginWord r 36+marginWord r 37+FacePilot.total (Rank.fee (pricesFor r)) 190+FacePilot.total (marginWord r) 36 = marginWord r 38 at total
  change 150881568334*2^36 < marginWord r 38*10^9 at paid
  have t := Int.ediv_mul_le (-(FacePilot.total (fun k => matrixWord r k*matrixWord r k) 500)) (by decide : (64:ℤ)≠0)
  rw [← tr,sum_eq] at t
  have trace : (marginWord r 36:ℝ)*64 ≤ -(∑ k ∈ range 500,(matrixWord r k:ℝ)^2) := by
    exact_mod_cast (show marginWord r 36*64 ≤ -(∑ k ∈ range 500,(matrixWord r k)^2) from by simpa [sq] using t)
  have angle : (marginWord r 37:ℝ) ≤ -(∑ i ∈ range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048) := by
    rw [ang,sum_eq,Int.cast_neg,Int.cast_sum]
    exact neg_le_neg (sum_le_sum fun i _ => FaceLeaf0.angle_rounding _)
  rw [sum_eq,sum_eq] at total
  have sumid : (marginWord r 36:ℝ)+marginWord r 37+ (∑ h ∈ range 190,(Rank.fee (pricesFor r) h:ℝ)) + (∑ f ∈ range 36,(marginWord r f:ℝ)) = marginWord r 38 := by exact_mod_cast total
  have strict : 150881568334*(2:ℝ)^36 < (marginWord r 38:ℝ)*10^9 := by exact_mod_cast paid
  linarith only [strict,sumid,trace,angle]
#print axioms strict_margin
end
end T20.Chamber.Move
