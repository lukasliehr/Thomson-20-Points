import T20.OctaOrder
import T20.OctaBalance
import T20.OctaEdgeRoutes
import T20.OctaPairExpansion
namespace T20.Octa.Accounting
open CaseGeometry TerminalDomain Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem pairs_fwd : ∀ p : Fin 190, (Order.pair p).1 < (Order.pair p).2 ∧
    pairIndex (Order.pair p).1 (Order.pair p).2 = p.val := by decide +kernel
private theorem pairs_rev : ∀ i j : Fin 20, i<j →
    Order.pair (Fin.ofNat 190 (pairIndex i j)) = (i,j) := by decide +kernel

def pairEquiv : Fin 190 ≃ {e : Fin 20 × Fin 20 // e.1<e.2} where
  toFun p := ⟨Order.pair p,(pairs_fwd p).1⟩
  invFun e := Fin.ofNat 190 (pairIndex e.val.1 e.val.2)
  left_inv p := by simp [(pairs_fwd p).2]
  right_inv e := by apply Subtype.ext;exact pairs_rev _ _ e.property

theorem pairSum (f : Fin 20 → Fin 20 → ℝ) :
    (∑ i,∑ j,if i<j then f i j else 0) = ∑ p : Fin 190,f (Order.pair p).1 (Order.pair p).2 := by
  let P := fun e : Fin 20 × Fin 20 => e.1<e.2
  letI : DecidablePred P := fun (e : Fin 20 × Fin 20) => inferInstanceAs (Decidable (e.1<e.2))
  let F := fun e : Fin 20 × Fin 20 => f e.1 e.2
  have h := sum_subtype (univ.filter P) (p:=P) (F:=inferInstanceAs (Fintype {e : Fin 20 × Fin 20 // e.1<e.2})) (by simp) F
  rw [sum_filter,Fintype.sum_prod_type] at h
  exact h.trans (pairEquiv.sum_comp (fun e => F e.val)).symm

private theorem shuffle {ι κ μ : Type} (s : Finset ι) (a : Finset κ) (b : Finset μ) (f : ι → κ → μ → ℝ) :
    (∑ i ∈ s,∑ j ∈ a,∑ k ∈ b,f i j k) = ∑ j ∈ a,∑ k ∈ b,∑ i ∈ s,f i j k := by
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm

def root (Y : Config) (z : Order.T) : ℝ :=
  let (i,a,b) := z
  ∑ k : Fin 6, ∑ c ∈ range FactorData.rootCols[rootBlock i k]!,
    (EndpointRoot.weight Y i k c a*EndpointRoot.weight Y i k c b) *
      TerminalRooted.circle (product Y i a) (product Y i b) (product Y a b) k.val

def onPair (f : Order.T → ℝ) (p : Fin 190) := ∑ k : Fin 6,f (Order.repeated (Order.pair p).1 (Order.pair p).2 k)
def onTriple (f : Order.T → ℝ) (t : Fin 1140) := ∑ k : Fin 6,f (Order.distinct (coords t).1 (coords t).2.1 (coords t).2.2 k)

theorem roots (Y : Config) :
    EndpointRoot.contribution Y = (∑ i : Fin 20,root Y (i,i,i)) +
      ((∑ p : Fin 190,onPair (root Y) p) + ∑ t : Fin 1140,onTriple (root Y) t) := by
  apply Eq.trans _ (Order.regroup (root Y))
  apply sum_congr rfl
  intro i _
  simp only [root]
  conv_lhs => arg 2; ext k; rw [shuffle]
  rw [shuffle]

def Z (Y : Config) (a b : Fin 20) : ℝ :=
  ∑ k : Fin 12,∑ c : Fin 20,zonalWeight k c a*zonalWeight k c b*(zFormula k).val (product Y a b)

theorem zonals (Y : Config) :
    zonalContribution Y = (∑ i : Fin 20,Z Y i i) +
      ∑ p : Fin 190, (Z Y (Order.pair p).1 (Order.pair p).2 + Z Y (Order.pair p).2 (Order.pair p).1) := by
  have h : zonalContribution Y = ∑ i,∑ j,Z Y i j := by
    unfold zonalContribution Z
    conv_lhs => arg 2;ext k;rw [shuffle]
    rw [shuffle]
  rw [h,T20.sum_diag_cross]
  exact congrArg (_+·) (pairSum (fun i j => Z Y i j+Z Y j i))

def share (Y : Config) (i j k : Fin 20) :=
  if i<j ∧ k≠i ∧ k≠j then Marked.ev (normCoord i j (product Y i j)) (PairExpansion.share i j k.val) else 0

def pairShare (Y : Config) (p : Fin 190) := ∑ k : Fin 20,share Y (Order.pair p).1 (Order.pair p).2 k
def tripleShare (Y : Config) (t : Fin 1140) := onTriple (fun z => share Y z.1 z.2.1 z.2.2) t

theorem shares (Y : Config) : (∑ p : Fin 190,pairShare Y p) = ∑ t : Fin 1140,tripleShare Y t := by
  have rep (p) : onPair (fun z => share Y z.1 z.2.1 z.2.2) p = 0 := by
    simp [onPair,Order.repeated,Fin.sum_univ_six,share]
  have h := Order.regroup (fun z => share Y z.1 z.2.1 z.2.2)
  change _ = (∑ i : Fin 20,share Y i i i) + ((∑ p,onPair (fun z => share Y z.1 z.2.1 z.2.2) p) + ∑ t,tripleShare Y t) at h
  simp only [rep,sum_const_zero,zero_add] at h
  have singles : (∑ i : Fin 20,share Y i i i) = 0 := by simp [share]
  rw [singles,zero_add] at h
  refine Eq.trans ?_ h
  unfold pairShare
  rw [← pairSum (fun i j => ∑ k,share Y i j k)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases e : i<j <;> simp [e,share]

def facePart (Y : Config) (r : Fin 96) (side : Bool) : ℝ :=
  let (i,j,k,l) := sourceEdgeLabels r
  let a := if side then l else k
  edgeWeight r (normProduct Y i j)*TwoFace.phi (1/3) (1/16) (product Y i j) (product Y i a) (product Y j a)
def triangleOf (r : Fin 96) (side : Bool) := Fin.ofNat 1140 (edgeRoute[2*r.val+(if side then 1 else 0)]!)
def edgeLocal (Y : Config) (t : Fin 1140) :=
  ∑ r : Fin 96, ((if triangleOf r false = t then facePart Y r false else 0) +
    (if triangleOf r true = t then facePart Y r true else 0))
theorem edges (Y : Config) : (∑ t : Fin 1140,edgeLocal Y t) = ∑ r : Fin 96,edgeTerm Y r := by
  unfold edgeLocal
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_add_distrib]
  simp only [sum_ite_eq,mem_univ,if_true]
  unfold facePart edgeTerm
  rcases sourceEdgeLabels r with ⟨i,j,k,l⟩
  simp [mul_add]

def pricePair (Y : Config) (p : Fin 190) := TerminalMinorant.price (data (Order.pair p).1 (Order.pair p).2) (product Y (Order.pair p).1 (Order.pair p).2)
def zonalPair (Y : Config) (p : Fin 190) := Z Y (Order.pair p).1 (Order.pair p).2 + Z Y (Order.pair p).2 (Order.pair p).1
def wsosLocal (Y : Config) (t : Fin 1140) := ∑ b ∈ range (blockBank t).size,blockTerm (blockBank t)[b]! t Y

theorem balance_of_local_identities (Y : Config)
    (diag : (∑ i,root Y (i,i,i)) + (∑ i,Z Y i i) = (traceCost:ℝ))
    (pairs : ∀ p : Fin 190, pricePair Y p = pairShare Y p + onPair (root Y) p + zonalPair Y p)
    (triples : ∀ t : Fin 1140, residual t Y = tripleShare Y t - onTriple (root Y) t - edgeLocal Y t - wsosLocal Y t) :
    Balance Y := by
  have hp := sum_congr (s₁:=univ) rfl fun p _ => pairs p
  have ht := sum_congr (s₁:=univ) rfl fun t _ => triples t
  simp only [sum_add_distrib] at hp
  simp only [sum_sub_distrib] at ht
  have he : totalPrice Y = ∑ p,pricePair Y p := pairSum _
  unfold Balance
  rw [he,roots,zonals]
  change _ = _ + ((∑ i,Z Y i i)+∑ p,zonalPair Y p) + (∑ t,wsosLocal Y t) + _
  linarith only [diag,hp,ht,shares Y,edges Y]

#print axioms balance_of_local_identities
end
end T20.Octa.Accounting
