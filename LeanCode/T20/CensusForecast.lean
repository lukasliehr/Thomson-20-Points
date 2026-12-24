import T20.CensusOrdinaryDegree
namespace T20.PackedCensus
open T20.Hull20 T20.CensusAssociation CAP Finset
noncomputable section
def degrees (g : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => degrees g i + (fastPop (CAP.slot 24 g i)) * 2^(5*i)
theorem degrees_slots (g n : Nat) : degrees g n = CAP.packSum 5 n (fun k => fastPop (CAP.slot 24 g k)) := by
  induction n with
  | zero => simp [degrees,CAP.packSum]
  | succ n ih => rw [degrees,ih]; simp only [CAP.packSum,sum_range_succ]
theorem degreeAt (g : Nat) (i : Vertex) : CAP.slot 5 (degrees g 20) i.val = Census.degree (laneGraph 24 g) i := by
  rw [degrees_slots,CAP.slot_packSum _ _ _ _ _ i.isLt,fastPop_eq,pop_degree]
  intro k hk
  have lim : Census.degree (laneGraph 24 g) ⟨k,hk⟩ ≤ 20 := card_le_univ _
  rw [fastPop_eq,pop_degree g ⟨k,hk⟩]
  omega

def sum4 (f : Vertex → Nat) (i v a b : Vertex) := f i + f v + f a + f b
def forecast (base old child : Nat) (i v a b : Vertex) :=
  (base + sum4 (fun k => unitOrZero (fastPop (CAP.slot 24 child k.val))) i v a b) -
    sum4 (fun k => unitOrZero (CAP.slot 5 old k.val)) i v a b

theorem hist_sum (g : Nat) : graphHist g = ∑ k : Vertex, unitOrZero (Census.degree (laneGraph 24 g) k) := by
  rw [graphHist,sumRows_sum,←Fin.sum_univ_eq_sum_range]; simp_rw [pop_degree]

theorem forecast_eq {g move near : Nat} {i v a b : Vertex} (iv : i≠v) (ia : i≠a) (ib : i≠b)
    (va : v≠a) (vb : v≠b) (ab : a≠b) (hm : move < 2^20) (hn : near < 2^20)
    (ne : near = move ||| marked i a b) (unused : col24 g v.val = 0)
    (sub : (col24 g i.val &&& CensusAssociation.spread move) = CensusAssociation.spread move) :
    let child := PackedCensus.cutWord g i.val v.val move near
    forecast (graphHist g) (degrees g 20) child i v a b = graphHist child := by
  intro child
  let f := fun k => unitOrZero (Census.degree (laneGraph 24 g) k)
  let h := fun k => unitOrZero (Census.degree (laneGraph 24 child) k)
  have oth : ∀ k, k≠i → k≠v → k≠a → k≠b → f k = h k :=
    fun _ ki kv ka kb => congrArg unitOrZero (ordinary_degree iv ki kv ka kb hm hn ne unused sub).symm
  have e := sum_four iv ia ib va vb ab oth
  simp only [forecast,sum4,hist_sum,fastPop_eq,pop_degree,degreeAt]
  change (∑ k, f k) + (h i+h v+h a+h b) - (f i+f v+f a+f b) = ∑ k, h k
  omega

def guardForecast (g move near : Nat) (i v a b : Vertex) :=
  (i != v) && (i != a) && (i != b) && (v != a) && (v != b) && (a != b) &&
  Nat.blt move 1048576 && Nat.blt near 1048576 &&
  Nat.beq near (move ||| marked i a b) && Nat.beq (col24 g v.val) 0 &&
  Nat.beq (col24 g i.val &&& CensusAssociation.spread move) (CensusAssociation.spread move)

theorem useForecast {g move near : Nat} {i v a b : Vertex} (ok : guardForecast g move near i v a b = true) :
    let child := PackedCensus.cutWord g i.val v.val move near
    forecast (graphHist g) (degrees g 20) child i v a b = graphHist child := by
  simp only [guardForecast,Bool.and_eq_true,bne_iff_ne,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨iv,ia⟩,ib⟩,va⟩,vb⟩,ab⟩,lm⟩,ln⟩,e⟩,u⟩,s⟩ := ok
  exact forecast_eq iv ia ib va vb ab lm ln e u s
end
end T20.PackedCensus
