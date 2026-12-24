import T20.OctaCanonicalValues
import T20.OctaKernelAxes
import T20.OctaPhysicalPairs
namespace T20.Octa.Canonical
open Shapes FactorPolynomial Separation.Poly TerminalChebyshev CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def va : Fin 3 → Fin 3 := ![1,0,0]
def vb : Fin 3 → Fin 3 := ![2,2,1]
def ax1 : Fin 3 → Fin 3 := ![0,0,1]
def ax2 : Fin 3 → Fin 3 := ![1,2,2]
def ax3 : Fin 3 → Fin 3 := ![2,1,0]

private theorem separate {t : Fin 1140} (ht : labelOK t) (r : Fin 3) :
    v t r.val ≠ v t (va r).val ∧ v t r.val ≠ v t (vb r).val := by
  obtain ⟨_,_,_,h₀,h₁,h₂,_⟩ := ht
  fin_cases r <;> simp [va,vb,h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂]

private theorem real_product {t : Fin 1140} (ht : labelOK t) (Y : Config) (a : Fin 3) :
    F t Y (physical (shape t) a) = product Y (v t (Shapes.left a)) (v t (Shapes.right a)) := by
  rw [physical_eval _ _ _ ht,(ht.1 a).1]
  unfold ordPair
  by_cases h : v t (Shapes.left a) ≤ v t (Shapes.right a)
  · simp [min_eq_left h,max_eq_right h]
  · simp [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),product,real_inner_comm]

private theorem at_q (t : Fin 1140) (Y : Config) (u v w : Form) (k : Nat) :
    F t Y (TripleExpansion.qkernel u v w k) = TerminalRooted.circle (F t Y u) (F t Y v) (F t Y w) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [TripleExpansion.qkernel,I_eval,TerminalRooted.circle]
  | one => simp [TripleExpansion.qkernel,sub_eval,mul_eval,TerminalRooted.circle]
  | more n h₀ h₁ => simp [TripleExpansion.qkernel,I_eval,sub_eval,mul_eval,sq_eval,TerminalRooted.circle,h₀,h₁];ring

private theorem kernel_at (t : Fin 1140) (r : Fin 3) (k : Fin 6) :
  ((shape t).kernels[r.val]!)[k.val]! = (List.range (EndpointRoot.arity (v t r) k (v t (va r)))).map
    (extractRow (v t r) k (v t (va r)) (v t (vb r))) := by
  fin_cases r <;> fin_cases k <;> rfl

theorem beta_eval {t : Fin 1140} (ht : labelOK t) (Y : Config) (r : Fin 3) (k : Fin 6) (α β : Nat) :
    F t Y (Canonical.beta (shape t) r k α β) = EndpointRoot.bilinear (v t r) k
      (v t (va r)) (v t (vb r)) (sourceCoordinate t Y α) (sourceCoordinate t Y β) := by
  rw [EndpointRoot.degree_bilinear]
  have ha := (separate ht r).1
  have hb := (separate ht r).2
  simp only [Canonical.beta,frac_eval _ _ _ (2^56) (by decide),E,Squares.total_value,Expr.v_mul,
    Rank.Zonal.const_value,Squares.cheb_value,EndpointRoot.arity,if_neg ha,if_neg hb,kernel_at,sum_div]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  have hi' : i < EndpointRoot.arity (v t r) k (v t (va r)) := by simpa [EndpointRoot.arity,ha] using mem_range.mp hi
  have get : (List.range (6-k.val))[i]? = some i := by simp [mem_range.mp hi]
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_map,get,Option.map_some,Option.getD_some]
  change (_:ℝ)*(mode i (E t Y (TripleExpansion.X α))*mode j (E t Y (TripleExpansion.X β)))/_ = _
  rw [X_eval,X_eval]
  ring

private theorem root_fields (t : Fin 1140) (Y : Config) (r : Fin 3) (ht : labelOK t) :
    F t Y (physical (shape t) (ax1 r)) = product Y (v t r) (v t (va r)) ∧
    F t Y (physical (shape t) (ax2 r)) = product Y (v t r) (v t (vb r)) ∧
    F t Y (physical (shape t) (ax3 r)) = product Y (v t (va r)) (v t (vb r)) ∧
    sourceCoordinate t Y (ax1 r) = normProduct Y (v t r) (v t (va r)) ∧
    sourceCoordinate t Y (ax2 r) = normProduct Y (v t r) (v t (vb r)) := by
  simp only [real_product ht,point_eq ht]
  have prod_sym (a b : Fin 20) : product Y a b = product Y b a := real_inner_comm _ _
  have norm_sym (a b : Fin 20) : normProduct Y a b = normProduct Y b a := by simp [normProduct,min_comm,max_comm,prod_sym]
  fin_cases r <;> simp [ax1,ax2,ax3,va,vb,Shapes.left,Shapes.right,prod_sym,norm_sym]

theorem rooted_eval {t : Fin 1140} (ht : labelOK t) (Y : Config) (r : Fin 3) :
    F t Y (rooted (shape t) r) = Accounting.root Y (v t r,v t (va r),v t (vb r)) := by
  have a1 : (if r.val=2 then 1 else 0) = (ax1 r).val := by fin_cases r <;> rfl
  have a2 : (if r.val=0 then 1 else 2) = (ax2 r).val := by fin_cases r <;> rfl
  have a3 : 3-(ax1 r).val-(ax2 r).val = (ax3 r).val := by fin_cases r <;> rfl
  obtain ⟨u,v,w,x,y⟩ := root_fields t Y r ht
  simp only [rooted,a1,a2,a3,sum_eval,mul_eval,at_q,u,v,w,Accounting.root]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [beta_eval ht Y r k,x,y,← sum_mul,EndpointRoot.physical_bilinear,mul_comm]
#print axioms rooted_eval
end
end T20.Octa.Canonical
