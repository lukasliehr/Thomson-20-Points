import T20.SpokeBinding
namespace T20.Spoke.Render
open Rank Rank.Fraction GeometryC11Majorant
noncomputable section

def shortPoly (u : Fraction) :=
  let y := (lit 50*u*u-lit 17).divBy 33
  (horner y [645353916225723826176, 322676958112861913088, 242007718584646434816, 201673098820538695680, 176463961467971358720, 158817565321174222848, 145582768211076370944, 135183999053142344448, 126734999112320947920, 119694165828303117480, 113709457536887961606, 108540845830665781533]).divBy 524288000000000000000

def epsQ : Fraction := (lit 954421807771244597599234910109131295650454664547717).divBy
  156499968000000000000000000000000000000000000000000000000

private theorem power_series (y : ℝ) : Zonal.eval y [645353916225723826176, 322676958112861913088, 242007718584646434816, 201673098820538695680, 176463961467971358720, 158817565321174222848, 145582768211076370944, 135183999053142344448, 126734999112320947920, 119694165828303117480, 113709457536887961606, 108540845830665781533] / 524288000000000000000 =
   (1230914909793327/1000000000000000)*y^0 + (1230914909793327/2000000000000000)*y^1 + (3692744729379981/8000000000000000)*y^2 + (1230914909793327/3200000000000000)*y^3 + (8616404368553289/25600000000000000)*y^4 + (77547639316979601/256000000000000000)*y^5 + (284341344162258537/1024000000000000000)*y^6 + (528062496301337283/2048000000000000000)*y^7 + (1584187488904011849/6553600000000000000)*y^8 + (2992354145707577937/13107200000000000000)*y^9 + (56854728768443980803/262144000000000000000)*y^10 + (108540845830665781533/524288000000000000000)*y^11 := by
  norm_num [Zonal.eval]
  <;> ring

theorem shortPoly_val (x y z : ℝ) (u : Fraction) : val x y z (shortPoly u)=L (val x y z u) := by
  unfold shortPoly
  rw [divBy_val _ _ _ _ (by decide : 0<524288000000000000000),horner_val,divBy_val _ _ _ _ (by decide : 0<33),
    sub_val,mul_val,mul_val,lit_val,lit_val]
  push_cast
  rw [power_series]
  change _=L _
  unfold L
  rw [show (50*val x y z u*val x y z u-17)/33=(50*(val x y z u)^2-17)/33 by ring]

theorem eps_val (x y z : ℝ) : val x y z epsQ=eps := by
  rw [epsQ,divBy_val _ _ _ _ (by decide),lit_val]
  norm_num [eps]

def spokeSpan : Bern.Span := ⟨2736,7780⟩
def farSpan : Bern.Span := ⟨-10000,7780⟩

def cosineExpr : Fraction :=
  let u := sideAt spokeSpan 0
  let v := sideAt spokeSpan 1
  let w := sideAt farSpan 2
  lit 0 - ((w-u*v)*shortPoly u*shortPoly v + 2*(lit 4+epsQ)*epsQ)

theorem cosine_expr (x y z : ℝ) : val x y z cosineExpr =
    -angleUpper (Bern.SpokeCone.arg spokeSpan x) (Bern.SpokeCone.arg spokeSpan y) (Bern.SpokeCone.arg farSpan z) := by
  simp only [cosineExpr,sub_val,mul_val,add_val,lit_val,shortPoly_val,sideAt_val,two_val,eps_val,angleUpper,
    Int.cast_zero,Int.cast_ofNat,zero_sub]
  rfl

theorem majorant {P : CAP.Bernstein.Params} {p scale W : ℕ} (ok : bind P p scale W cosineExpr=true)
    (u v w : ℝ) (hu : spokeSpan.contains (10*u)) (hv : spokeSpan.contains (10*v)) (hw : farSpan.contains (10*w)) :
    -(CAP.Bernstein.pEval P p (spokeSpan.coord (10*u)) (spokeSpan.coord (10*v)) (farSpan.coord (10*w)))/scale =
      angleUpper u v w := by
  rw [neg_div,bind_eq ok,cosine_expr,Bern.SpokeCone.param (by decide : 0<Bern.width spokeSpan) hu,
    Bern.SpokeCone.param (by decide : 0<Bern.width spokeSpan) hv,
    Bern.SpokeCone.param (by decide : 0<Bern.width farSpan) hw,neg_neg]
#print axioms majorant
end
end T20.Spoke.Render
