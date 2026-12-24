import T20.Chamber.Squares
namespace T20.ReferenceStage.Price.SOS
open CAP.Bernstein Finset T20.Octa T20.Octa.Squares T20.Separation.Poly
noncomputable section

/-- The reference blocks have 43 fractional bits, so their square roots
require more than the 32-bit signed slots used in the chamber input. -/
def basisOf (d : ℕ) :=
  if d=2 then #[0,64,8,1,128,72,16,65,9,2] else WsosData.basis d

def column64 (B : WsosData.Block) (c : ℕ) : Expr :=
  let E := basisOf B.d
  totalE (fun h => Rank.Zonal.const (sdig 64 B.coefficients (B.cols*h+c)) * basisE E[h]!) E.size

def sum64 (B : WsosData.Block) := totalE (fun c => let g := column64 B c; g*g) B.cols

structure Word where
  form : WsosData.Block
  word : ℕ
  exponent : ℕ
  checked : signedCheck (params form.d) word 1 (sum64 form)=true

def Word.value (b : Word) (x y z : ℝ) :=
  pEval (params b.form.d) b.word x y z / (2:ℝ)^(2*b.exponent)

theorem Word.nonnegative (b : Word) (x y z : ℝ) : 0 ≤ b.value x y z := by
  have h := T20.Separation.Poly.check_sound (signed_sound b.checked) x y z
  simp only [Nat.cast_one,one_mul,sum64,total_value,Expr.v_mul] at h
  rw [Word.value,←h]
  exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)

#print axioms Word.nonnegative
end
end T20.ReferenceStage.Price.SOS
