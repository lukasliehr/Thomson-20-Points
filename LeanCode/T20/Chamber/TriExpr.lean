import T20.Chamber.TriCoordinates
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val circ circ_val)
open Finset CaseGeometry TerminalChebyshev
noncomputable section

def modeR (a : A) (j : ℕ) : R :=
  ⟨Octa.Squares.chebE (.var a) j,1,by decide⟩

theorem basis (a : A) (j : ℕ) (x y z : ℝ) :
    (modeR a j).val x y z = mode j (![x,y,z] a) := by
  simp only [modeR,R.val,Octa.Squares.cheb_value,Separation.Poly.Expr.v_var,Nat.cast_one,div_one]

def beta (B : Bank) (i : Label) (n : Fin 6) (j l : Label) (a b : A) :=
  (sigma 6 fun f => sigma 6 fun g =>
    let c := B.gram i n j l f g
    if c=0 then R.nat 0 else R.int c*modeR a f.val*modeR b g.val).divide (2^92)

def rooted (W : Certificate) (B : Bank) (t : T) (i j l : Label) (a b c : A) :=
  sigma 6 fun n =>
    beta B i n j l a b * circ (U W t a) (U W t b) (U W t c) n.val

def payment (D : Matrices) (t : T) (a : A) (k : Label) :=
  (sigma 11 fun n => R.int (Octa.sdig 64 (D.splits (key t a) k) n.val) * modeR a n.val).divide (2^46)

theorem mode_at (W : Certificate) (Y : Config) (t : T) (a : A) (j : ℕ) :
    value W Y t (modeR a j) = mode j (arg W Y t a) := by
  rw [value,basis]
  fin_cases a <;> rfl

theorem beta_at (W : Certificate) (Y : Config) (B : Bank) (t : T)
    (i j l : Label) (n : Fin 6) (a b : A) :
    value W Y t (beta B i n j l a b) = B.value i n j l (arg W Y t a) (arg W Y t b) := by
  simp only [value,beta,R.val_div _ _ (by decide : 0 < 2^92),sigma_val,
    Nat.cast_pow,Nat.cast_ofNat,Bank.value,sum_div]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  split_ifs with h
  · simp [h]
  · rw [R.val_mul,R.val_mul,R.val_int]
    have ha := mode_at W Y t a f.val
    have hb := mode_at W Y t b g.val
    unfold value at ha hb
    rw [ha,hb]
    ring

theorem payment_at (W : Certificate) (D : Matrices) (Y : Config) (t : T) (a : A)
    {i j k : Label} (ij : i<j) (ki : k ≠ i) (kj : k ≠ j) (pair : key t a=label i j) :
    value W Y t (payment D t a k) = (D.factors W Y).sh i j k := by
  rw [Factors.sh,if_pos ⟨ij,ki,kj⟩]
  simp only [value,payment,R.val_div _ _ (by decide : 0 < 2^46),sigma_val,
    Nat.cast_pow,Nat.cast_ofNat,Matrices.factors,sum_div]
  refine sum_congr rfl fun m _ => ?_
  have h := mode_at W Y t a m.val
  unfold value at h
  rw [R.val_mul,R.val_int,h,arg,pair]
  ring

#print axioms beta_at
#print axioms payment_at
end
end T20.Chamber.Price.Tri
