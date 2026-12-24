import T20.OctaCanonicalRoots
import T20.OctaWiring
namespace T20.Octa.Canonical
open Shapes FactorPolynomial Separation.Poly TerminalChebyshev WsosData CaseGeometry
open CAP.Bernstein Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

private theorem axis_at (t : Fin 1140) (a : Fin 3) : (shape t).axes[a.val]! = invAxis t (sourceAxis t a) := by fin_cases a <;> rfl

theorem permuted_coord {t : Fin 1140} (ht : labelOK t) (hw : wiring t) (Y : Config) (a : Fin 3) :
    sourceCoordinate t Y (shape t).axes[a.val]! = cellCoord t a Y := by
  rw [axis_at]
  unfold sourceCoordinate cellCoord
  rw [(ht.1 ⟨sourceAxis t a,(hw.2.1 a).1⟩).2.2]

theorem sigma_eval {t : Fin 1140} (ht : labelOK t) (hw : wiring t) (Y : Config) (b : Nat)
    (h : Squares.checkBlock (sourceRole t).1 b=true) :
    F t Y (sigma (shape t) b) = ∑ c ∈ range ((blockBank t)[b]!).cols,(column (blockBank t)[b]! t c Y)^2 := by
  have eq := Squares.check_sound_real h t Y
  apply Eq.trans _ eq
  simp only [sigma,show (shape t).bank=(sourceRole t).1 from rfl,frac_eval _ _ _ (2^56) (by decide),E,Squares.total_value]
  rw [show ((2^56:Nat):ℝ) = (2:ℝ)^56 by norm_num]
  apply congrArg (fun z : ℝ => z/2^56)
  unfold pEval
  simp only [Squares.params,CAP.Bernstein.coef,Nat.reduceSub]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  change Expr.value (if _ then _ else _) _ _ _ = _
  split
  · rename_i h0
    change _ = (((CAP.slot 128 _ _:Nat):ℤ)-2^111:ℤ) * _
      * (cellCoord t 1 Y)^j * (cellCoord t 2 Y)^k
    rw [h0]; simp [Expr.v_lit]
  · simp only [Expr.v_mul,Expr.value_pow,Rank.Zonal.const_value]
    change _*((E t Y (TripleExpansion.X (shape t).axes[0]!))^i*(E t Y (TripleExpansion.X (shape t).axes[1]!))^j*
      (E t Y (TripleExpansion.X (shape t).axes[2]!))^k) = _
    have p0 : sourceCoordinate t Y (shape t).axes[0]! = cellCoord t 0 Y := permuted_coord ht hw Y 0
    have p1 : sourceCoordinate t Y (shape t).axes[1]! = cellCoord t 1 Y := permuted_coord ht hw Y 1
    have p2 : sourceCoordinate t Y (shape t).axes[2]! = cellCoord t 2 Y := permuted_coord ht hw Y 2
    simp only [X_eval,p0,p1,p2]
    ring

def P (t : Fin 1140) (Y : Config) (a : Nat) := product Y (axisPair t a).1 (axisPair t a).2
private theorem data_prod {t : Fin 1140} (ht : labelOK t) (Y : Config) (a : Fin 3) :
    F t Y (physical (shape t) a) = P t Y (axis t a) := physical_eval t Y a ht

private theorem det_eval {t : Fin 1140} (ht : labelOK t) (hw : wiring t) (Y : Config) :
    F t Y (TripleExpansion.gramDet (physical (shape t) 0) (physical (shape t) 1) (physical (shape t) 2)) =
    Bern.det (P t Y 0) (P t Y 1) (P t Y 2) := by
  have p0 : F t Y (physical (shape t) 0) = P t Y (axis t 0) := data_prod ht Y 0
  have p1 : F t Y (physical (shape t) 1) = P t Y (axis t 1) := data_prod ht Y 1
  have p2 : F t Y (physical (shape t) 2) = P t Y (axis t 2) := data_prod ht Y 2
  simp only [TripleExpansion.gramDet,sub_eval,plus_eval,mul_eval,I_eval,sq_eval,p0,p1,p2]
  have sqs := (hw.1.map fun n => (P t Y n)^2).sum_eq
  have pds := (hw.1.map (P t Y)).prod_eq
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.prod_cons,List.prod_nil,mul_one] at sqs pds
  unfold Bern.det
  push_cast
  linear_combination 2*pds-sqs

def aligned (t : Fin 1140) (Y : Config) : ℝ := (1-P t Y 0)*(1-P t Y 1)*(1-P t Y 2)

private theorem prod_axes (t : Fin 1140) (Y : Config) :
    P t Y 0 = product Y (coords t).1 (coords t).2.1 ∧
    P t Y 1 = product Y (coords t).1 (coords t).2.2 ∧
    P t Y 2 = product Y (coords t).2.1 (coords t).2.2 := by
  unfold P axisPair
  generalize coords t = z
  rcases z with ⟨i,j,k⟩
  exact ⟨rfl,rfl,rfl⟩
theorem weight_eval {t : Fin 1140} (ht : labelOK t) (hw : wiring t) (Y : Config) (w : Nat) (bound : w<9) :
    F t Y (Canonical.weight (shape t) w) = Octa.weight w t Y := by
  have hwts := (hw.1.map (fun n => 1-P t Y n)).prod_eq
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hwts
  have d := det_eval ht hw Y
  obtain ⟨p0,p1,p2⟩ := prod_axes t Y
  have u0 : F t Y (physical (shape t) 0) = P t Y (axis t 0) := data_prod ht Y 0
  have u1 : F t Y (physical (shape t) 1) = P t Y (axis t 1) := data_prod ht Y 1
  have u2 : F t Y (physical (shape t) 2) = P t Y (axis t 2) := data_prod ht Y 2
  have normed (a : Fin 3) : F t Y (TripleExpansion.frac (TripleExpansion.X (shape t).axes[a.val]!) 1) = cellCoord t a Y := by
    rw [frac_eval _ _ _ 1 (by decide),X_eval,permuted_coord ht hw Y a];norm_num
  have ax0 : F t Y (TripleExpansion.frac (TripleExpansion.X (shape t).axes[0]!) 1) = cellCoord t 0 Y := normed 0
  have ax1 : F t Y (TripleExpansion.frac (TripleExpansion.X (shape t).axes[1]!) 1) = cellCoord t 1 Y := normed 1
  have ax2 : F t Y (TripleExpansion.frac (TripleExpansion.X (shape t).axes[2]!) 1) = cellCoord t 2 Y := normed 2
  interval_cases w
  · change F t Y (TripleExpansion.I 1) = 1
    rw [I_eval]; norm_num
  · change F t Y (TripleExpansion.gramDet _ _ _) = _
    rw [d,p0,p1,p2];rfl
  · unfold Canonical.weight
    simp only [Nat.reduceEqDiff,if_false,if_true]
    rw [sub_eval,mul_eval,C_eval,d,mul_eval,mul_eval,sub_eval,sub_eval,sub_eval,I_eval,u0,u1,u2]
    norm_num only [Int.cast_one]
    rw [hwts]
    change Bern.det (P t Y 0) (P t Y 1) (P t Y 2) - _*((1-P t Y 0)*((1-P t Y 1)*(1-P t Y 2))) =
      supportPoly (product Y (coords t).2.1 (coords t).2.2) (product Y (coords t).1 (coords t).2.2)
        (product Y (coords t).1 (coords t).2.1) 0.798
    rw [←p0,←p1,←p2]; norm_num [supportPoly,Bern.det];ring
  · change F t Y (TripleExpansion.plus (TripleExpansion.I 1) (TripleExpansion.frac (TripleExpansion.X (shape t).axes[0]!) 1)) = _
    rw [plus_eval,I_eval,ax0]; norm_num [Octa.weight]
  · change F t Y (TripleExpansion.plus (TripleExpansion.I 1) (TripleExpansion.frac (TripleExpansion.X (shape t).axes[1]!) 1)) = _
    rw [plus_eval,I_eval,ax1]; norm_num [Octa.weight]
  · change F t Y (TripleExpansion.plus (TripleExpansion.I 1) (TripleExpansion.frac (TripleExpansion.X (shape t).axes[2]!) 1)) = _
    rw [plus_eval,I_eval,ax2]; norm_num [Octa.weight]
  · change F t Y (TripleExpansion.sub (TripleExpansion.I 1) (TripleExpansion.frac (TripleExpansion.X (shape t).axes[0]!) 1)) = _
    rw [sub_eval,I_eval,ax0]; norm_num [Octa.weight]
  · change F t Y (TripleExpansion.sub (TripleExpansion.I 1) (TripleExpansion.frac (TripleExpansion.X (shape t).axes[1]!) 1)) = _
    rw [sub_eval,I_eval,ax1]; norm_num [Octa.weight]
  · change F t Y (TripleExpansion.sub (TripleExpansion.I 1) (TripleExpansion.frac (TripleExpansion.X (shape t).axes[2]!) 1)) = _
    rw [sub_eval,I_eval,ax2]; norm_num [Octa.weight]

#print axioms weight_eval
end
end T20.Octa.Canonical
