import T20.SpokeEnvelope
import Mathlib.Tactic.Linarith
namespace T20.Bern.Spoke
open CAP CAP.Bernstein Finset
noncomputable section

def linearOK (P : Params) (X Y Z p q r a b : ℕ) : Bool :=
  Nat.blt ((((p+q+r)*(2*P.A)+a+b)) <<< (3*P.n)) (1 <<< (P.V-1)) &&
  UniPos.geTest P.V (cube P.n) (p*X+q*Y+r*Z+a*binomJ P) (((p+q+r)*P.A+b)*binomJ P)

theorem linear_sound {P : Params} {X Y Z : ℕ} {u v : ℕ → ℝ} {x y z : ℝ} {p q r a b : ℕ}
    (hp : Pre P) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i)
    (hx : Encloses P X u v x) (hy : Encloses P Y u v y) (hz : Encloses P Z u v z)
    (ok : linearOK P X Y Z p q r a b=true) :
    (b:ℝ) ≤ p*x+q*y+r*z+a := by
  obtain ⟨bound,t⟩ := Bool.and_eq_true_iff.mp ok
  have size : ((p+q+r)*(2*P.A)+a+b)*2^(3*P.n) < 2^(P.V-1) := by
    simpa only [Nat.blt_eq,Nat.shiftLeft_eq,one_mul] using bound
  obtain ⟨f,hX,hf,mass,xf⟩ := hx
  obtain ⟨g,hY,hg,_,yg⟩ := hy
  obtain ⟨h,hZ,hh,_,zh⟩ := hz
  have room (e) : ((p+q+r)*(2*P.A)+a+b)*cJ P.n e < 2^(P.V-1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (cJ_le P.n e)) size
  have lhs (e) (he : e<(P.n+1)*(P.n+1)*(P.n+1)) : p*f e+q*g e+r*h e+a*cJ P.n e < 2^(P.V-1) := by
    refine lt_of_le_of_lt ?_ (room e)
    have sum := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left p (hf e he)) (Nat.mul_le_mul_left q (hg e he)))
      (Nat.mul_le_mul_left r (hh e he))
    nlinarith only [sum,Nat.zero_le (b*cJ P.n e)]
  have rhs (e) (_ : e<(P.n+1)*(P.n+1)*(P.n+1)) : ((p+q+r)*P.A+b)*cJ P.n e < 2^(P.V-1) := by
    apply lt_of_le_of_lt _ (room e)
    apply Nat.mul_le_mul_right
    nlinarith only [Nat.zero_le ((p+q+r)*P.A),Nat.zero_le a]
  have cmp := UniPos.geTest_sound P.V _ (fun e => p*f e+q*g e+r*h e+a*cJ P.n e)
      (fun e => ((p+q+r)*P.A+b)*cJ P.n e) hp.1 lhs rhs
      (by simpa only [packSum_add,packSum_mul,binomJ_eq,hX,hY,hZ] using! t)
  have read := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv) cmp
  simp only [Phi_add,Phi_smul,Phi_cJ,Nat.cast_mul,Nat.cast_add] at read
  have f1 := mul_le_mul_of_nonneg_left xf (Nat.cast_nonneg p : (0:ℝ)≤p)
  have f2 := mul_le_mul_of_nonneg_left yg (Nat.cast_nonneg q : (0:ℝ)≤q)
  have f3 := mul_le_mul_of_nonneg_left zh (Nat.cast_nonneg r : (0:ℝ)≤r)
  apply le_of_mul_le_mul_right _ mass
  unfold Jv at f1 f2 f3 ⊢
  linarith only [read,f1,f2,f3]

theorem eliminate_gram {P : Params} {X Y Z : ℕ} {u v : ℕ → ℝ} {x y z : ℝ} {p q r a b : ℕ}
    (hp : Pre P) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i)
    (hx : Encloses P X u v x) (hy : Encloses P Y u v y) (hz : Encloses P Z u v z)
    (negative : y≤0) (ok : linearOK P X Y Z p q r a b=true) :
    (b:ℝ) ≤ p*x+r*z+a := by
  have h := linear_sound hp hu hv hx hy hz ok
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) negative]
#print axioms eliminate_gram
end
end T20.Bern.Spoke
