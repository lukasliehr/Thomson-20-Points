import T20.OctaActualRoot
import T20.OctaWsosData

namespace T20.Octa
open CaseGeometry TerminalDomain TerminalChebyshev Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def sourceRole (t : Fin 1140) := WsosData.roles[t.val]!
def blockBank (t : Fin 1140) := WsosData.banks[(sourceRole t).1]!
def sourceAxis (t : Fin 1140) (a : Nat) : Nat :=
  let r := (sourceRole t).2
  if a=0 then r.1 else if a=1 then r.2.1 else r.2.2
def cellCoord (t : Fin 1140) (a : Nat) (Y : Config) := coordinate t (sourceAxis t a) Y

def weight (w : Nat) (t : Fin 1140) (Y : Config) : ℝ :=
  let i := (coords t).1
  let j := (coords t).2.1
  let k := (coords t).2.2
  match w with
  | 0 => 1
  | 1 => Bern.det (product Y i j) (product Y i k) (product Y j k)
  | 2 => supportPoly (product Y j k) (product Y i k) (product Y i j) 0.798
  | 3 => 1+cellCoord t 0 Y
  | 4 => 1+cellCoord t 1 Y
  | 5 => 1+cellCoord t 2 Y
  | 6 => 1-cellCoord t 0 Y
  | 7 => 1-cellCoord t 1 Y
  | 8 => 1-cellCoord t 2 Y
  | _ => 0

def column (B : WsosData.Block) (t : Fin 1140) (c : Nat) (Y : Config) : ℝ :=
  let E := WsosData.basis B.d
  ∑ h ∈ range E.size, (sdig 32 B.coefficients (B.cols*h+c):ℝ)/2^28 *
    (mode (E[h]!%8) (cellCoord t 0 Y) * mode ((E[h]!/8)%8) (cellCoord t 1 Y) *
      mode (E[h]!/64) (cellCoord t 2 Y))

def blockTerm (B : WsosData.Block) (t : Fin 1140) (Y : Config) :=
  weight B.w t Y * ∑ c ∈ range B.cols,(column B t c Y)^2

def wsosContribution (Y : Config) : ℝ :=
  ∑ t : Fin 1140, ∑ j ∈ range (blockBank t).size, blockTerm (blockBank t)[j]! t Y

private theorem support_rows : ∀ t : Fin 1140,
    (blockBank t).any (fun b => b.w == 2) = true →
    triangle mask5 (coords t).1 (coords t).2.1 (coords t).2.2 := by decide +kernel

private theorem inCube {Y : Config} (h : Hull mask5 Y) (t : Fin 1140) (a : Nat) :
    cellCoord t a Y ∈ Set.Icc (-1:ℝ) 1 := by
  have ab : (coords t).1 < (coords t).2.1 := (triples_covered.1 t).1
  have bc : (coords t).2.1 < (coords t).2.2 := (triples_covered.1 t).2.1
  unfold cellCoord coordinate axisPair
  split_ifs
  · exact normalized h _ _ ab
  · exact normalized h _ _ (ab.trans bc)
  · exact normalized h _ _ bc

theorem wsos_nonneg {Y : Config} (hy : admissible Y) (h : Hull mask5 Y) : 0 ≤ wsosContribution Y := by
  apply sum_nonneg
  intro t _
  apply sum_nonneg
  intro j hj
  let B := (blockBank t)[j]!
  have hj' : j < (blockBank t).size := mem_range.mp hj
  have brows : B = (blockBank t)[j]'hj' := getElem!_pos (blockBank t) j hj'
  have a := inCube h t 0
  have b := inCube h t 1
  have c := inCube h t 2
  apply mul_nonneg _ (sum_nonneg fun _ _ => sq_nonneg _)
  change 0 ≤ weight B.w t Y
  unfold weight
  generalize ww : B.w = w
  match w with
  | 0 => norm_num
  | 1 => exact Bern.gram_det hy _ _ _
  | 2 =>
    have face := support_rows t ((Array.any_eq_true).mpr ⟨j,hj',by rw [← brows]; exact beq_iff_eq.mpr ww⟩)
    exact support798 h face
  | 3 => change 0 ≤ 1+cellCoord t 0 Y; linarith only [a.1]
  | 4 => change 0 ≤ 1+cellCoord t 1 Y; linarith only [b.1]
  | 5 => change 0 ≤ 1+cellCoord t 2 Y; linarith only [c.1]
  | 6 => change 0 ≤ 1-cellCoord t 0 Y; linarith only [a.2]
  | 7 => change 0 ≤ 1-cellCoord t 1 Y; linarith only [b.2]
  | 8 => change 0 ≤ 1-cellCoord t 2 Y; linarith only [c.2]
  | n+9 => exact (le_rfl : (0:ℝ) ≤ 0)

/-- Exact signed accounting identity remaining for the octahedral certificate.
The rooted quadratic form includes the g feature at the root and at every endpoint, as in beta(). -/
def Balance (Y : Config) : Prop :=
  totalPrice Y - (∑ t : Fin 1140,residual t Y) + traceCost =
    EndpointRoot.contribution Y + zonalContribution Y + wsosContribution Y + ∑ e : Fin 96, edgeTerm Y e

theorem factors_of_balance {Y : Config} (hy : admissible Y) (h : Hull mask5 Y) (balance : Balance Y) :
    (∑ t : Fin 1140,residual t Y) - traceCost ≤ totalPrice Y := by
  unfold Balance at balance
  linarith only [balance,EndpointRoot.contribution_nonneg hy,zonal_nonneg hy,wsos_nonneg hy h,
    sum_nonneg (s:=univ) (fun e _ => edge_nonneg h e)]

#print axioms factors_of_balance
end
end T20.Octa
