import T20.RefPrice.Trim
import T20.RefPrice.TripleProof
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)

open T20.Separation.Poly
open T20.Octa.Squares (totalE total_value)

def folded (b : SOS.Word) (ρ : A → A) : R :=
  let q := 2*b.form.d + 1
  let x := fun a => Expr.var (ρ a)
  ⟨totalE (fun k => totalE (fun j => totalE (fun i =>
    Rank.Zonal.const ((CAP.slot 128 b.word (i+q*(j+q*k)):Int)-2^111) * (x 0)^i)
      (q-k-j) * (x 1)^j) (q-k) * (x 2)^k) q,
    2^(2*b.exponent),by positivity⟩

theorem folded_at (W : Certificate) (Y : Config) (s : T) (b : SOS.Word) (ρ : A → A)
    (ok : Compact.cutoff (2*b.form.d+1) b.word = true) :
    value W Y s (folded b ρ) = b.value (arg W Y s (ρ 0)) (arg W Y s (ρ 1)) (arg W Y s (ρ 2)) := by
  simp only [folded,value,R.val,SOS.Word.value,total_value,Nat.cast_pow,Nat.cast_ofNat,
    Expr.v_mul,Expr.value_pow,Expr.v_var,Rank.Zonal.const_value,vec,sum_mul]
  apply congrArg (fun z : ℝ => z/2^(2*b.exponent))
  simp only [CAP.Bernstein.pEval,Octa.Squares.params,CAP.Bernstein.coef,Nat.reduceSub]
  refine Compact.truncate (q:=2*b.form.d+1) (fun k j i =>
    (((CAP.slot 128 b.word (i+(2*b.form.d+1)*(j+(2*b.form.d+1)*k)):ℤ)-2^111:ℤ):ℝ) *
      arg W Y s (ρ 0)^i * arg W Y s (ρ 1)^j * arg W Y s (ρ 2)^k) ?_
  intro k hk j hj i hi large
  rw [Compact.slot ok hi hj hk large]
  simp

def compressed (b : SOS.Word) (ρ : A → A) :=
  if Compact.cutoff (2*b.form.d+1) b.word then folded b ρ else squarePoly b ρ

theorem same_value (W : Certificate) (Y : Config) (s : T) (b : SOS.Word) (ρ : A → A) :
    value W Y s (compressed b ρ) = value W Y s (squarePoly b ρ) := by
  rw [compressed]
  split
  · rename_i ok
    rw [folded_at W Y s b ρ ok,square_eval]
  · rfl
#print axioms same_value
end
end T20.ReferenceStage.Price
