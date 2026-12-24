import T20.Rank.RangeCheck
import T20.Rank.Labels
import T20.PairAccounting
import T20.FacePilot
namespace T20.Rank
open Routing Pair.Accounting
noncomputable section
def packG {α} (g : Fin 7 → ℤ) (k : (Fin 7 → ℤ) → α) :=
  Pair.forceInt (g 0) fun a => Pair.forceInt (g 1) fun b => Pair.forceInt (g 2) fun c =>
  Pair.forceInt (g 3) fun d => Pair.forceInt (g 4) fun e => Pair.forceInt (g 5) fun f =>
  Pair.forceInt (g 6) fun h => k ![a,b,c,d,e,f,h]
theorem packG_eq {α} (g : Fin 7 → ℤ) (k : (Fin 7 → ℤ) → α) : packG g k=k g := by
  simp only [packG,Pair.forceInt_eq]; congr 1; funext l; fin_cases l <;> rfl
def matrixG (u : Nat) (i j : Nat) (l : Fin 6) : ℤ :=
  FacePilot.total (fun a => FacePilot.signed u 32 ((rowOff l+a)*20+i)*FacePilot.signed u 32 ((rowOff l+a)*20+j)) (rowRank l)/16384
def g (u i j : Nat) : Fin 7 → ℤ := Fin.cases ((2:ℤ)^28) (fun l => matrixG u i j l)
def lowIdx (p h : Nat) := bytes p (12*h) 2
def highIdx (p h : Nat) := bytes p (12*h+2) 2
def fee (p h : Nat) : ℤ :=
  let q := bytes p (12*h+4) 8
  if q<2^63 then q else (q:ℤ)-2^64

def testPrice (m u p h : Nat) := CAP.frcN (Pair.firstLabel h) fun i => CAP.frcN (Pair.secondLabel h) fun j =>
  if (Pair.adj m i).testBit j then fee p h == 0 else
  CAP.frcN (lowIdx p h) fun a => CAP.frcN (highIdx p h) fun b =>
  a≤b && b<5933 && packG (g u i j) (fun G => Radial.booked a b G (fee p h))
def priceBlock (m u p start count : Nat) := CAP.frcN m fun mask => CAP.frcN u fun matrix => CAP.frcN p fun fees =>
  CAP.Enum.allBelow (fun j => testPrice mask matrix fees (start+j)) count
private theorem force_nat {α} (n) (k : Nat → α) : CAP.frcN n k=k n := rfl
theorem price_physical {m u p h : Nat} (ok : testPrice m u p h=true)
    (nonedge : (Pair.adj m (Pair.firstLabel h)).testBit (Pair.secondLabel h) = false)
    (bind : ∀ (i : Fin 5933) l, (CAP.slot 80 (Radial.cols l) i.val:ℤ)-(Pair.bias:ℤ)=Radial.sample i l) :
    ∃ a b : Fin 5933, a.val=lowIdx p h ∧ b.val=highIdx p h ∧ ∀ t : ℝ,
      Radial.point a≤t → t≤Radial.point b →
      (fee p h*262144+12*2^26:ℤ) ≤ (2^26:ℝ)*Radial.price (g u (Pair.firstLabel h) (Pair.secondLabel h)) t := by
  simp only [testPrice,force_nat,nonedge,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq,packG_eq] at ok
  refine ⟨⟨_,ok.1.1.trans_lt ok.1.2⟩,⟨_,ok.1.2⟩,rfl,rfl,?_⟩
  intro t a b
  exact Radial.checked_interval (by norm_num [g]) _ _ _ t a b bind ok.2
end
end T20.Rank
