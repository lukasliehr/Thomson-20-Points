import T20.Chamber.MoveBandLayout
namespace T20.Chamber.Move.Bands
open T20.Rank (lowIdx highIdx)
open CaseGeometry FaceQueue
open FaceLeaf0 (firstV secondV)
noncomputable section

def impossible (d s : ℕ) : Prop :=
  6800000 ≤ bottom d (edgeId s 4) ∨ top d (edgeId s 4) ≤ 6313600 ∨
    ∃ l : Fin 4,top d (edgeId s l.val) ≤ 7841600
instance (d s) : Decidable (impossible d s) := by unfold impossible;infer_instance

theorem capped {r Y} (hy : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two) (pos : Realization r Y) (p : H)
    (ne : isEdge (graph r) p=false)
    (strong : mode (entry (graph r) p)=2) (cut : impossible (entryDomain r) (entry (graph r) p)) :
    product Y (firstV p) (secondV p) ≤ 0.425 := by
  let i := firstV p
  let j := secondV p
  let s := entry (graph r) p
  let d := entryDomain r
  have ij : i<j := (Pair.endpoint_full p).1
  have data := all_common (graph r) p
  obtain ⟨ab,ib,jb,mid,f,g,both⟩ := data.2 strong
  obtain ⟨ia,ja⟩ := data.1 (by omega)
  by_contra! highProd
  have hull := pos.choose
  obtain ⟨x,y,t,u,w⟩ := hull.nonedgeHigh i j ij.ne ne highProd
  have common (x y) (tx : triangle (maskFor r) x y i) (ty : triangle (maskFor r) x y j) : x=a s ∨ x=b s :=
    both x ((hull.symmetric ..).trans tx.2.2.2.2.2) ((hull.symmetric ..).trans ty.2.2.2.2.2)
  have cx := common x y t u
  have cy := both y t.2.2.2.2.1 u.2.2.2.2.1
  have weak : product Y (a s) (b s) < 0.425 := by
    have xy := t.1
    change y=a s ∨ y=b s at cy
    rcases cx with e|e <;> rcases cy with l|l <;> subst x <;> subst y <;>
      first | contradiction | exact w | exact (show product Y (b s) (a s)=product Y (a s) (b s) from real_inner_comm ..) ▸ w
  have enforced := hull.enforced hy hs hu two f g ij.ne highProd weak
  have midbound : low d (edgeId s 4) ≤ product Y (a s) (b s) ∧ product Y (a s) (b s) ≤ high d (edgeId s 4) :=
    joins_edge pos mid
  have side (l : Fin 4) : 0.4901 < high d (edgeId s l.val) := by
    fin_cases l
    · exact enforced.2.1.trans_le (joins_edge pos ia).2
    · exact enforced.2.2.2.1.trans_le (joins_edge pos ja).2
    · exact enforced.2.2.1.trans_le (joins_edge pos ib).2
    · exact enforced.2.2.2.2.trans_le (joins_edge pos jb).2
  change impossible d s at cut
  rcases cut with lo|hi|⟨l,small⟩
  · have floor : (6800000:ℝ)≤bottom d (edgeId s 4) := by exact_mod_cast lo
    have e := midbound.1.trans_lt weak
    unfold low size at e
    push_cast at e
    linarith only [floor,e]
  · have ceil : (top d (edgeId s 4):ℝ)≤6313600 := by exact_mod_cast hi
    have gap : 0.3946 < high d (edgeId s 4) := enforced.1.trans_le midbound.2
    unfold high size at gap;push_cast at gap;linarith only [ceil,gap]
  · have ceil : (top d (edgeId s l.val):ℝ)≤7841600 := by exact_mod_cast small
    have too := side l
    unfold high size at too;push_cast at too;linarith only [ceil,too]

def Upper (g : Fin 2) (p : H) (d paid : ℕ) :=
    initialHigh g p+4096 ≤ (highIdx paid p:ℤ) ∨
    (5837 ≤ highIdx paid p ∧ mode (entry g p)=2 ∧ impossible d (entry g p))
instance (g p d paid) : Decidable (Upper g p d paid) := by unfold Upper;infer_instance

theorem upper_price {r Y} (hy : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two) (pos : Realization r Y) (p : H)
    (ne : isEdge (graph r) p=false)
    (pass : Upper (graph r) p (entryDomain r) (pricesFor r)) :
    product Y (firstV p) (secondV p) ≤ ((highIdx (pricesFor r) p:ℝ)-4096)/4096 := by
  rcases pass with base|⟨high,opp,empty⟩
  · have cmp : (initialHigh (graph r) p:ℝ)+4096 ≤ highIdx (pricesFor r) p := by exact_mod_cast base
    have h := baseline (g:=graph r) pos.choose p
    linarith only [h.2,cmp]
  · have enough : (5837:ℝ) ≤ highIdx (pricesFor r) p := by exact_mod_cast high
    linarith only [enough,capped hy hs hu two pos p ne opp empty]
#print axioms upper_price
end
end T20.Chamber.Move.Bands
