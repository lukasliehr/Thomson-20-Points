import T20.OctaCanonical
import T20.OctaGramSlice
namespace T20.Octa.EndpointRoot
open Shapes Finset FactorDot
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem sum_active (i : Fin 20) (k : Fin 6) (j : Fin 20) (f : Nat → ℝ) :
    (∑ r ∈ active i k j,f r) = ∑ d ∈ range (arity i k j),f (rowPos i k j d) := by
  have e := (Bool.and_eq_true_iff.mp (spans i k j)).1
  have rows := beq_iff_eq.mp e
  have ee : (featureList i k j).toFinset = active i k j := by simp only [featureList,active,List.toFinset_filter,List.toFinset_range]
  have nd : (featureList i k j).Nodup := (List.nodup_range.filter ..)
  rw [←ee,List.sum_toFinset _ nd,rows,List.map_map]
  simpa [List.toFinset_range] using (List.sum_toFinset (f ∘ rowPos i k j) (List.nodup_range (n:=arity i k j))).symm

theorem degree_row (i : Fin 20) (k : Fin 6) (j : Fin 20) (n : Nat) (hn : n<arity i k j) :
    RootExpansion.deg i k (rowPos i k j n) = n :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (spans i k j)).2 n (List.mem_range.mpr hn))

theorem decode (i : Fin 20) (k : Fin 6) (a b : Fin 20) (h n : Nat) (hn : n<arity i k b) :
    Canonical.G k.val n (extractRow i k a b h) =
      proposed (RootGram.matrices (RootExpansion.blockId i k)) (rowPos i k a h) (rowPos i k b n) := by
  let word := ((RootGram.matrices (RootExpansion.blockId i k))[rowPos i k a h]!).dots
  let st := starts[(6*i.val+k.val)*20+b.val]!
  by_cases hk : k=0
  · subst k
    by_cases hz : n=0
    · subst n; rfl
    · simp only [Canonical.G,Fin.val_zero,if_pos rfl,if_neg hz,extractRow] 
      change sdig 80 (Routing.bytes word (10*st) (10*(arity i 0 b-1))) (n-1) = _
      have off : rowPos i 0 b n = st+(n-1) := by simp [rowPos,hz,st]
      rw [off]
      change (CAP.slot 80 _ (n-1):ℤ)-2^79 = (CAP.slot 80 word (st+(n-1)):ℤ)-2^79
      rw [slice_slot _ _ _ _ (by omega)]
  · have hk' : k.val≠0 := fun e => hk (Fin.ext e)
    have off : rowPos i k b n = st+n := by simp [rowPos,hk,st]
    rw [off]
    simp only [Canonical.G,hk',if_false,extractRow,hk,Nat.sub_zero]
    change (CAP.slot 80 (Routing.bytes word (10*st) (10*arity i k b)) n:ℤ)-2^79 = (CAP.slot 80 word (st+n):ℤ)-2^79
    rw [slice_slot _ _ _ _ hn]

theorem degree_bilinear (i : Fin 20) (k : Fin 6) (a b : Fin 20) (x y : ℝ) :
    bilinear i k a b x y =
      ∑ u ∈ range (arity i k a),∑ v ∈ range (arity i k b),
        ((Canonical.G k.val v (extractRow i k a b u):ℝ)/2^56) *
        TerminalChebyshev.mode u x * TerminalChebyshev.mode v y := by
  unfold bilinear
  rw [sum_active]
  apply sum_congr rfl
  intro u hu
  rw [sum_active]
  apply sum_congr rfl
  intro v hv
  rw [degree_row _ _ _ _ (mem_range.mp hu),degree_row _ _ _ _ (mem_range.mp hv),decode _ _ _ _ _ _ (mem_range.mp hv)]
  simp [RootExpansion.gramQ]

#print axioms degree_bilinear
end
end T20.Octa.EndpointRoot
