import T20.RefPrice.Squares
import T20.RefPrice.Range
namespace T20.ReferenceStage.Price
open Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Separation.Poly
def squarePoly (b : SOS.Word) (ρ : A → A) : R :=
  let q := 2*b.form.d + 1
  let x := fun a => Expr.var (ρ a)
  ⟨Octa.Squares.totalE (fun k => Octa.Squares.totalE (fun j => Octa.Squares.totalE (fun i =>
    let c := (CAP.slot 128 b.word (i+q*(j+q*k)):Int)-2^111
    if c=0 then .lit 0 else Rank.Zonal.const c * ((x 0)^i*(x 1)^j*(x 2)^k)) q) q) q,
    2^(2*b.exponent),by positivity⟩

theorem square_eval (W : Certificate) (Y : Config) (t : T) (b : SOS.Word) (ρ : A → A) :
    value W Y t (squarePoly b ρ) = b.value (arg W Y t (ρ 0)) (arg W Y t (ρ 1)) (arg W Y t (ρ 2)) := by
  simp only [squarePoly,value,R.val,SOS.Word.value,Octa.Squares.total_value,Nat.cast_pow,Nat.cast_ofNat]
  apply congrArg (fun z : ℝ => z/2^(2*b.exponent))
  simp only [CAP.Bernstein.pEval,Octa.Squares.params,CAP.Bernstein.coef,Nat.reduceSub]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  change Expr.value (if _ then _ else _) _ _ _ = _
  split
  · rename_i h0
    rw [h0]
    simp [Expr.v_lit]
  · simp only [Expr.v_mul,Expr.value_pow,Rank.Zonal.const_value,Expr.v_var,vec]
    ring


#print axioms square_eval
end
end T20.ReferenceStage.Price
