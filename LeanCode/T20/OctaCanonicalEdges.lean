import T20.OctaCanonicalSquares
import T20.OctaWiring
namespace T20.Octa.Canonical
open Shapes Separation.Poly FactorPolynomial CaseGeometry Finset
open TripleExpansion (X I C frac sq)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem orderedProduct (Y : Config) (i j : Fin 20) :
    product Y (ordPair i j).1 (ordPair i j).2 = product Y i j := by
  by_cases h : i≤j
  · simp [ordPair,min_eq_left h,max_eq_right h]
  · simp [ordPair,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),product,real_inner_comm]

private theorem source_sorted : ∀ r : Fin 96, (sourceEdgeLabels r).1 < (sourceEdgeLabels r).2.1 ∧
    Accounting.triangleOf r false ≠ Accounting.triangleOf r true := by decide +kernel

private theorem square_edge (t : Fin 1140) (Y : Config) (z : Nat × Nat) (hr : z.1<96) :
    F t Y (edgeWeight (side t z)) =
      Octa.edgeWeight (Fin.ofNat 96 z.1) (sourceCoordinate t Y (invAxis t z.2)) := by
  have hv : (Fin.ofNat 96 z.1).val=z.1 := Nat.mod_eq_of_lt hr
  simp only [edgeWeight,side,frac_eval _ _ _ (2^86) (by decide),E,Squares.total_value,Expr.v_mul,sum_div,
    Rank.Zonal.const_value,Squares.cheb_value,Octa.edgeWeight,edgeFit,hv]
  apply sum_congr rfl
  intro c _
  rw [←pow_two]
  change ((∑ f ∈ _ , (_:ℝ)*TerminalChebyshev.mode f (E t Y (X (invAxis t z.2)))))^2/_ = _
  rw [X_eval,show ((2^86:Nat):ℝ)=(2^43:ℝ)^2 by norm_num,← div_pow,Finset.sum_div]
  congr 1
  exact sum_congr rfl fun f _ => by ring

private theorem phi_swap (p u v : ℝ) : TwoFace.phi (1/3) (1/16) p v u = TwoFace.phi (1/3) (1/16) p u v := by unfold TwoFace.phi;ring

private theorem face_eq (Y : Config) (r : Fin 96) (s : Bool) :
    Accounting.facePart Y r s =
      let e := sourceEdgeLabels r
      let u := if s then e.2.2.2 else e.2.2.1
      Octa.edgeWeight r (normProduct Y e.1 e.2.1) *
      TwoFace.phi (1/3) (1/16) (product Y e.1 e.2.1) (product Y e.1 u) (product Y e.2.1 u) := by
  unfold Accounting.facePart
  cases h : sourceEdgeLabels r with
  | mk i e => rcases e with ⟨j,k,l⟩;rfl

private theorem polynomial_edge {t : Fin 1140} (ht : labelOK t) (Y : Config) (r a : Nat)
    (sideData : Side) (hs : sideData.1=a) (ha : a<3) :
    F t Y (edgeTerm (shape t) sideData) = F t Y (edgeWeight sideData) *
      TwoFace.phi (1/3) (1/16) (P t Y (axis t a)) (P t Y (axis t ((a+1)%3))) (P t Y (axis t ((a+2)%3))) := by
  have h0 : F t Y (physical (shape t) a) = product Y (e t a).1 (e t a).2 := physical_eval t Y ⟨a,ha⟩ ht
  have h1 : F t Y (physical (shape t) ((a+1)%3)) = product Y (e t ((a+1)%3)).1 (e t ((a+1)%3)).2 :=
    physical_eval t Y ⟨_,Nat.mod_lt _ (by decide)⟩ ht
  have h2 : F t Y (physical (shape t) ((a+2)%3)) = product Y (e t ((a+2)%3)).1 (e t ((a+2)%3)).2 :=
    physical_eval t Y ⟨_,Nat.mod_lt _ (by decide)⟩ ht
  simp only [edgeTerm,hs,mul_eval,plus_eval,sub_eval,sq_eval,C_eval,I_eval,h0,h1,h2]
  congr 1
  unfold TwoFace.phi P e
  norm_num

theorem edge_value {t : Fin 1140} (ht : labelOK t) (Y : Config) (z : Nat × Nat) (hz : incident t z) :
    let r := Fin.ofNat 96 z.1
    F t Y (Canonical.edgeTerm (shape t) (side t z)) =
      Accounting.facePart Y r (decide (Accounting.triangleOf r false ≠ t)) := by
  dsimp only
  let r := Fin.ofNat 96 z.1
  let a : Nat := invAxis t z.2
  let i := (sourceEdgeLabels r).1
  let j := (sourceEdgeLabels r).2.1
  let k := (sourceEdgeLabels r).2.2.1
  let l := (sourceEdgeLabels r).2.2.2
  have eq : sourceEdgeLabels r=(i,j,k,l) := rfl
  let u := if Accounting.triangleOf r false ≠ t then l else k
  have h : z.1<96 ∧ z.2<3 ∧ a<3 ∧ e t a=(i,j) ∧ Accounting.triangleOf r false≠Accounting.triangleOf r true ∧
      (Accounting.triangleOf r false=t ∨ Accounting.triangleOf r true=t) ∧
      ((e t ((a+1)%3) = ordPair i u ∧ e t ((a+2)%3) = ordPair j u) ∨
        (e t ((a+1)%3) = ordPair j u ∧ e t ((a+2)%3) = ordPair i u)) := by
    unfold incident at hz
    exact hz
  obtain ⟨hr,_,ha',E,_,_,others⟩ := h
  have src : i<j := (source_sorted r).1
  have ab : sourceCoordinate t Y a=normProduct Y i j := by rw [coord_sorted,E]; simp [normProduct,min_eq_left src.le,max_eq_right src.le]
  have hp := physical_eval t Y (⟨a,ha'⟩ : Fin 3) ht
  have hq := physical_eval t Y (⟨(a+1)%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) ht
  have hs := physical_eval t Y (⟨(a+2)%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) ht
  change F t Y (physical (shape t) a) = _ at hp
  change F t Y (physical (shape t) ((a+1)%3)) = _ at hq
  change F t Y (physical (shape t) ((a+2)%3)) = _ at hs
  rw [E] at hp
  rw [polynomial_edge ht Y z.1 a (side t z) rfl ha',square_edge t Y z hr,ab,face_eq]
  simp only [decide_eq_true_eq]
  change _ * TwoFace.phi _ _ (product Y (e t a).1 (e t a).2)
    (product Y (e t ((a+1)%3)).1 (e t ((a+1)%3)).2) (product Y (e t ((a+2)%3)).1 (e t ((a+2)%3)).2) =
    _ * TwoFace.phi _ _ (product Y i j) (product Y i u) (product Y j u)
  rw [E]
  rcases others with H|H
  · rw [H.1,H.2,orderedProduct,orderedProduct]
  · rw [H.1,H.2,orderedProduct,orderedProduct,phi_swap]

def edgeListForm (S : Shape) := S.sides.foldr (fun e b => TripleExpansion.plus (edgeTerm S e) b) (TripleExpansion.I 0)

private theorem fold_value (t : Fin 1140) (Y : Config) (f : Side → Form) (l : List Side) :
    F t Y (l.foldr (fun e b => TripleExpansion.plus (f e) b) (TripleExpansion.I 0)) = (l.map fun e => F t Y (f e)).sum := by
  induction l with
  | nil => simp [I_eval]
  | cons e es ih => simp [plus_eval,ih]

private def receive (t : Fin 1140) (Y : Config) (z : Nat × Nat) : ℝ :=
  let r := Fin.ofNat 96 z.1
  Accounting.facePart Y r (decide (Accounting.triangleOf r false ≠ t))

private def relevant (t : Fin 1140) (n : Nat) : List (Nat × Nat) :=
  let r := Fin.ofNat 96 n
  (if Accounting.triangleOf r false=t then [(n,faceAxis t r)] else []) ++
    (if Accounting.triangleOf r true=t then [(n,faceAxis t r)] else [])

private def edgeById (t : Fin 1140) (Y : Config) (r : Fin 96) :=
  (if Accounting.triangleOf r false=t then Accounting.facePart Y r false else 0) +
  (if Accounting.triangleOf r true=t then Accounting.facePart Y r true else 0)

private theorem gather (t : Fin 1140) (Y : Config) (l : List Nat) :
    ((l.flatMap (relevant t)).map (receive t Y)).sum = (l.map fun n => edgeById t Y (Fin.ofNat 96 n)).sum := by
  induction l with
  | nil => simp
  | cons n ns ih =>
    let r := Fin.ofNat 96 n
    have single := (source_sorted r).2
    by_cases h0 : Accounting.triangleOf r false=t <;> by_cases h1 : Accounting.triangleOf r true=t
    · exact (single (h0.trans h1.symm)).elim
    all_goals simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    all_goals change _ + _ = edgeById t Y r + _
    all_goals congr 1
    all_goals dsimp only [r] at h0 h1 ⊢
    all_goals simp at h0 h1
    all_goals simp [relevant,receive,edgeById,h0,h1]

theorem edge_list_eval {t : Fin 1140} (ht : labelOK t) (hw : wiring t) (Y : Config) :
    F t Y (edgeListForm (shape t)) = Accounting.edgeLocal Y t := by
  rw [edgeListForm,fold_value]
  change (((sortedAttachments[t.val]!).map (side t)).map _).sum = _
  rw [List.map_map]
  have hm : (sortedAttachments[t.val]!.map (fun z => F t Y (edgeTerm (shape t) (side t z)))) =
      sortedAttachments[t.val]!.map (receive t Y) := by
    apply List.map_congr_left
    intro z hz
    exact edge_value ht Y z (hw.2.2.2 z hz)
  change (sortedAttachments[t.val]!.map (fun z => F t Y (edgeTerm (shape t) (side t z)))).sum = _
  rw [hm,(hw.2.2.1.map (receive t Y)).sum_eq]
  change (((List.range 96).flatMap (relevant t)).map (receive t Y)).sum = _
  rw [gather,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  change (∑ n ∈ range 96,edgeById t Y (Fin.ofNat 96 n)) = ∑ r : Fin 96,edgeById t Y r
  simpa using (Fin.sum_univ_eq_sum_range (fun n => edgeById t Y (Fin.ofNat 96 n)) 96).symm

#print axioms edge_list_eval
end
end T20.Octa.Canonical
