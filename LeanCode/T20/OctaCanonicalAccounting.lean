import T20.OctaWsosIndex
import T20.OctaCanonicalEdges
import T20.OctaCanonicalShares

namespace T20.Octa.Canonical
open Shapes FactorPolynomial TerminalDomain CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000


def BlockIdentities (t : Fin 1140) :=
  ∀ b < (blockBank t).size, Squares.checkBlock (sourceRole t).1 b=true

theorem squares_eval {t : Fin 1140} (ht : labelOK t) (hw : wiring t) (Y : Config) (blocks : BlockIdentities t) :
    let S := shape t
    let B := WsosData.banks[S.bank]!
    F t Y (FactorPolynomial.sum (fun b => TripleExpansion.mul (Canonical.weight S B[b]!.w) (sigma S b)) B.size) =
      Accounting.wsosLocal Y t := by
  change F t Y (FactorPolynomial.sum _ (blockBank t).size) = ∑ b ∈ range (blockBank t).size,blockTerm (blockBank t)[b]! t Y
  rw [sum_eval]
  apply sum_congr rfl
  intro b hb
  have ok : (blockBank t).all (fun q => decide (q.w<9)) = true := WsosIndex.weights_valid (⟨(sourceRole t).1,WsosIndex.banks_valid t⟩ : Fin 66)
  have wb : (blockBank t)[b]!.w < 9 := by
    rw [getElem!_pos (blockBank t) b (mem_range.mp hb)]
    exact of_decide_eq_true ((Array.all_eq_true).mp ok b (mem_range.mp hb))
  rw [mul_eval]
  change F t Y (Canonical.weight (shape t) (blockBank t)[b]!.w) * F t Y (sigma (shape t) b) = _
  rw [weight_eval ht hw Y _ wb,sigma_eval ht hw Y b (blocks b (mem_range.mp hb))]
  rfl

/-- Every term in the local trivariate accounting check now has its original
physical interpretation, including the signed contribution on each of the two faces. -/
theorem labelled_identity {t : Fin 1140} (ht : labelOK t) (hw : wiring t)
    (scalar : check (shape t)=true) (blocks : BlockIdentities t) (Y : Config) :
    residual t Y = Accounting.tripleShare Y t - Accounting.onTriple (Accounting.root Y) t -
      Accounting.edgeLocal Y t - Accounting.wsosLocal Y t := by
  have h := check_sound scalar (sourceCoordinate t Y 0) (sourceCoordinate t Y 1) (sourceCoordinate t Y 2)
  change F t Y (rhs (shape t)) = F t Y (remainder (shape t)) at h
  rw [remainder_eval] at h
  unfold rhs at h
  rw [sub_eval,sub_eval,sub_eval,mul_eval,I_eval,shares_eval ht Y] at h
  have hs := squares_eval ht hw Y blocks
  have he := edge_list_eval ht hw Y
  have hr := roots_eval ht Y
  change Accounting.tripleShare Y t - (2:ℤ)*F t Y (FactorPolynomial.sum (rooted (shape t)) 3) -
    F t Y (edgeListForm (shape t)) - _ = _ at h
  norm_num only [Int.cast_ofNat] at h
  rw [hr,he,hs] at h
  exact h.symm

#print axioms labelled_identity
end
end T20.Octa.Canonical
