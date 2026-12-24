import T20.Chamber.MoveIncidence
import T20.Chamber.MoveRadial
import T20.Chamber.MoveLedger
import T20.Rank.EnergyLedger
namespace T20.Chamber.Move
open T20.Rank (fee realFactor)
open Finset Pair.Accounting Faces
open T20.FaceLeaf0 (firstV secondV)
noncomputable section
def edgeRecord (g : Fin 2) (e : Faces.Edge) : Fin 190 :=
  ⟨Pair.rankOf (left g e).val (right g e).val,rank_bound _ _ ((mask_ready g).2.1 e).1⟩
def isEdge (g : Fin 2) (h : Fin 190) := (Pair.adj (mask g) (Pair.firstLabel h)).testBit (Pair.secondLabel h)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem multiplicity : ∀ (g : Fin 2) (h : Fin 190),
    (univ.filter (fun o : Occ => edgeRecord g (eid g o)=h)).card =
      if isEdge g h then 2 else 0 := by decide +kernel

def charge (r : Id) (Y : Config) (h : Fin 190) :=
  ‖Y (firstV h)-Y (secondV h)‖⁻¹ - 2*Harmonic.bandKernel Y rowRank (realFactor (matrixFor r)) (firstV h) (secondV h)

private theorem all_pairs (P : Fin 20 → Fin 20 → ℝ) : Harmonic.pairs P=∑ h : Fin 190,P (firstV h) (secondV h) := by
  let f := fun q => P (firstV (Fin.ofNat 190 q)) (secondV (Fin.ofNat 190 q))
  calc
    _ = Harmonic.pairs (fun i j => f (Pair.rankOf i j)) := by
      unfold Harmonic.pairs; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      split_ifs with lt
      · let h := Fin.ofNat 190 (Pair.rankOf i j)
        have eq : h.val=Pair.rankOf i j := Nat.mod_eq_of_lt (rank_bound i j lt)
        have v := Pair.endpoint_order i j lt
        change P i j=P (firstV h) (secondV h)
        exact congrArg₂ P (Fin.ext ((congrArg Pair.firstLabel eq).trans v.1)).symm (Fin.ext ((congrArg Pair.secondLabel eq).trans v.2)).symm
      · rfl
    _ = ∑ q ∈ range 190,f q := pairs_rank f
    _ = _ := (Fin.sum_univ_eq_sum_range f 190).symm.trans (sum_congr rfl fun h _ => congrArg (fun c => P (firstV c) (secondV c)) (Fin.ext (Nat.mod_eq_of_lt h.isLt)))

private theorem trace_eq (r : Id) :
    (∑ k ∈ range 500,(matrixWord r k:ℝ)^2)/64/2^36 =
    ∑ i : Fin 20, ∑ l : Fin 6,Harmonic.gram (realFactor (matrixFor r) l) i i := by
  let f := fun k => (matrixWord r k:ℝ)/2^21 * ((matrixWord r k:ℝ)/2^21)
  change _ = ∑ i : Fin 20, ∑ l : Fin 6, ∑ a : Fin (rowRank l),f ((rowOff l+a.val)*20+i.val)
  simp_rw [Nat.mul_comm _ 20]; rw [rows_layout,sum_div,sum_div]
  exact sum_congr rfl fun k _ => by dsimp [f]; ring

private theorem edge_sum (g : Fin 2) (Q : Fin 190 → ℝ) :
    ∑ o : Occ, Q (edgeRecord g (eid g o))/2 = ∑ h : Fin 190, if isEdge g h then Q h else 0 := by
  let map := fun o => edgeRecord g (eid g o)
  have id := sum_fiberwise_of_maps_to (s:=(univ : Finset Occ)) (t:=(univ : Finset (Fin 190))) (g:=map)
    (fun i _ => mem_univ (map i)) (fun i => Q (map i)/2)
  change (∑ i,Q (map i)/2)=_
  rw [← id]
  apply sum_congr rfl; intro h _
  calc
    _ = ∑ _o ∈ univ.filter (fun o => map o=h), Q h / 2 :=
      sum_congr rfl fun o ho => by rw [(mem_filter.mp ho).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change (((univ.filter (fun o : Occ => edgeRecord g (eid g o)=h)).card:Nat):ℝ)*(Q h/2) = _
      rw [multiplicity]
      split <;> push_cast <;> ring

theorem inside_charge (r : Id) (ok : recordOK r=true) (Y : Config) (hy : admissible Y)
    (hb : ∀ h : Fin 190, isEdge (graphId (fileFor r)) h=false →
      inProposedBand r h (Harmonic.dot3 (Y (firstV h)) (Y (secondV h)))) :
    -(∑ k ∈ range 500,(matrixWord r k:ℝ)^2)/64/2^36 +
    (∑ h : Fin 190,(fee (pricesFor r) h:ℝ))/2^36 +
    (∑ o : Occ, charge r Y (edgeRecord (graphId (fileFor r)) (eid (graphId (fileFor r)) o))/2) ≤ energy Y := by
  let g := graphId (fileFor r)
  let p := pricesFor r
  have bound (h : Fin 190) : (fee p h:ℝ)/2^36 ≤ if isEdge g h then 0 else charge r Y h := by
    by_cases e : isEdge g h=true
    · have w := test_at ok h
      change (if isEdge g h then fee p h==0 else _) = true at w
      rw [if_pos e] at w ⊢
      simp [beq_iff_eq.mp w]
    · have n : isEdge g h=false := Bool.eq_false_iff.mpr e
      rw [if_neg e]; exact nonedge_price r ok h Y hy n (hb h n)
  have sum := sum_le_sum (s:=univ) (fun h _ => bound h)
  rw [← sum_div] at sum
  have budget := Harmonic.subtract_kernels Y hy rowRank (realFactor (matrixFor r)) _ (fun _ _ _ => le_rfl)
  rw [all_pairs] at budget
  change _ + (∑ h : Fin 190,charge r Y h) ≤ _ at budget
  rw [neg_div,neg_div,trace_eq,edge_sum,add_assoc]
  apply le_trans _ budget
  apply add_le_add le_rfl
  apply le_trans (add_le_add sum le_rfl)
  rw [← sum_add_distrib]
  dsimp only [g]
  exact (sum_congr rfl fun h _ => by by_cases e : isEdge (graphId (fileFor r)) h=true <;> simp [e]).le
#print axioms inside_charge
end
end T20.Chamber.Move
