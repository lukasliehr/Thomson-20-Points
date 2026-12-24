import T20.OctaActualRoot
namespace T20.Octa.EndpointRoot
open Marked PairExpansion Finset TerminalChebyshev
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def activeTotal (i : Fin 20) (k : Fin 6) (a : Fin 20) (f : Nat → Coeffs) : Coeffs :=
  total (fun j => if enabled i k a j then f j else []) FactorData.roots[rootBlock i k]!.size

private theorem ev_activeTotal (i : Fin 20) (k : Fin 6) (a : Fin 20) (f : Nat → Coeffs) (x : ℝ) :
    ev x (activeTotal i k a f) = ∑ j ∈ active i k a, ev x (f j) := by
  rw [activeTotal,ev_total,active,sum_filter]
  exact sum_congr rfl fun h _ => by split <;> rfl

def productPoly (i : Fin 20) (k : Fin 6) (a b : Fin 20) (linear : Bool) :=
  activeTotal i k a fun f => activeTotal i k b fun g =>
    let left := if linear then [1] else cheb (RootExpansion.deg i k f)
    scale (RootExpansion.gramQ i k f g) (times left (cheb (RootExpansion.deg i k g)))

theorem product_diag (i : Fin 20) (k : Fin 6) (a b : Fin 20) (x : ℝ) :
    ev x (productPoly i k a b false) = bilinear i k a b x x := by
  simp only [productPoly,Bool.false_eq_true,if_false,ev_activeTotal,ev_scale,ev_times,ev_cheb,bilinear,mul_assoc]

private theorem degree_at_root : ∀ (i : Fin 20) (k : Fin 6), ∀ f ∈ active i k i, RootExpansion.deg i k f=0 := by decide +kernel

theorem product_linear (i : Fin 20) (a : Fin 20) (x y : ℝ) :
    ev x (productPoly i 0 i a true) = bilinear i 0 i a y x := by
  simp only [productPoly,if_true,ev_activeTotal,ev_scale,ev_times,ev,ev_cheb,bilinear]
  apply sum_congr rfl
  intro f hf
  rw [degree_at_root i 0 f hf]
  simp [mode]

def diagTest (i a : Fin 20) (k : Fin 6) :=
  agree (diag i a k.val) (productPoly i k a a false)

def linTest (i a : Fin 20) :=
  agree (plus [2*biasQ i] (linear i a)) (scale 2 (productPoly i 0 i a true))

end
end T20.Octa.EndpointRoot
