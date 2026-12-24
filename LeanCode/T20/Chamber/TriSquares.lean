import T20.Chamber.TriRoots
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

def poly (b : Sums.Unit) (ρ : A → A) : R :=
  let q := 2*b.form.d + 1
  let x := fun a => Expr.var (ρ a)
  ⟨Octa.Squares.totalE (fun k => Octa.Squares.totalE (fun j => Octa.Squares.totalE (fun i =>
    let c := (CAP.slot 128 b.word (i+q*(j+q*k)):Int)-2^111
    if c=0 then .lit 0 else Rank.Zonal.const c * ((x 0)^i*(x 1)^j*(x 2)^k)) q) q) q,
    2^(2*b.exponent),by positivity⟩

theorem vec (W : Certificate) (Y : Config) (t : T) (a : A) :
    ![arg W Y t 0,arg W Y t 1,arg W Y t 2] a = arg W Y t a := by
  fin_cases a <;> rfl

theorem poly_eval (W : Certificate) (Y : Config) (t : T) (b : Sums.Unit) (ρ : A → A) :
    value W Y t (poly b ρ) = b.value (arg W Y t (ρ 0)) (arg W Y t (ρ 1)) (arg W Y t (ρ 2)) := by
  simp only [poly,value,R.val,Sums.Unit.value,Octa.Squares.total_value,Nat.cast_pow,Nat.cast_ofNat]
  apply congrArg (fun z : ℝ => z/2^(2*b.exponent))
  simp only [CAP.Bernstein.pEval,Octa.Squares.params,CAP.Bernstein.coef,Nat.reduceSub]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  change Expr.value (if _ then _ else _) _ _ _ = _
  split
  · rename_i h0
    change _ = (((CAP.slot 128 _ _:Nat):ℤ)-2^111:ℤ) * _
      * (arg W Y t (ρ 1))^j * (arg W Y t (ρ 2))^k
    rw [h0]
    simp [Expr.v_lit]
  · simp only [Expr.v_mul,Expr.value_pow,Rank.Zonal.const_value,Expr.v_var,vec]
    ring

#print axioms poly_eval
end
end T20.Chamber.Price.Tri
