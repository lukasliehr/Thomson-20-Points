import T20.GridFastCells
import CAP.Enum.ListSound
import CAP.Core.Force
namespace T20.FineCells
open GridFraction CAP
noncomputable section

def detAt (u v w : I) (r : Q) (c : ℕ) :=
  let D := (u.d:ℤ)
  let x := endI u (c.testBit 0); let y := endI v (c.testBit 1); let z := endI w (c.testBit 2)
  decide (D^3*(r.d:ℤ)^2 ≤ (D^3-D*(x^2+y^2+z^2)+2*x*y*z)*r.n^2)

def axisAt (x y z : I) (r : Q) (raw index a : ℕ) :=
  decide (y.h^2 < (y.d:ℤ)^2) && decide (z.h^2 < (z.d:ℤ)^2) &&
    decide ((budgetFast false x y z r).le (Q.atom (signed raw (index+(1+a))))) &&
    decide ((budgetFast true x y z r).le (Q.atom (signed raw (index+(4+a)))))

def testTriple (m : ℕ) (hm : 0 < m) (i j k raw invs : ℕ) :=
  let index := (j*(4*m)+k)*19
  let u := fastBox m hm i; let v := fastBox m hm j; let w := fastBox m hm k
  let r := fastRecip m j k invs
  if signed raw index < 0 then true else
  decide (0<r.n) && Enum.allBelow (detAt u v w r) 8 &&
    axisAt u v w r raw index 0 && axisAt v w u r raw index 1 && axisAt w u v r raw index 2

theorem axis_sound {x y z r raw index a} (h : axisAt x y z r raw index a = true) :
    y.h^2 < (y.d:ℤ)^2 ∧ z.h^2 < (z.d:ℤ)^2 ∧ ∀ neg : Bool,
      (budgetFast neg x y z r).le (Q.atom (signed raw (index+((if neg then 4 else 1)+a)))) := by
  simp only [axisAt,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,fun b => by cases b; exact h.1.2; exact h.2⟩

theorem test_sound {m hm i j k raw invs} (h : testTriple m hm i j k raw invs=true) :
    fastAngle m hm i j k raw invs := by
  intro active
  unfold testTriple at h
  dsimp only at h
  change 0 ≤ signed raw ((j*(4*m)+k)*19) at active
  rw [if_neg (not_lt_of_ge active)] at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  refine ⟨⟨h.1.1.1.1,fun c => ?_⟩,fun a => ?_⟩
  · exact of_decide_eq_true ((Enum.allBelow_iff _ _).mp h.1.1.1.2 c.val c.isLt)
  · fin_cases a
    · exact axis_sound h.1.1.2
    · exact axis_sound h.1.2
    · exact axis_sound h.2

def sortedCheck (i j raw invs bits : ℕ) :=
  frcN raw fun d => frcN invs fun r =>
    Enum.allBelow (fun k => Nat.blt k j || !bits.testBit (128*j+k) || testTriple 32 (by decide) i j k d r) 128
theorem sortedCheck_sound {i j raw invs bits} (h : sortedCheck i j raw invs bits=true)
    (k : Fin 128) (jk : j≤k.val) (hit : bits.testBit (128*j+k.val)=true) :
    fastAngle 32 (by decide) i j k.val raw invs := by
  simp only [sortedCheck,frcN] at h
  have e := (Enum.allBelow_iff _ _).mp h k.val k.isLt
  apply test_sound
  simpa only [Bool.or_eq_true_iff,Nat.blt_eq,not_lt_of_ge jk,hit,Bool.not_true,Bool.false_eq_true,false_or] using e
#print axioms sortedCheck_sound
end
end T20.FineCells
