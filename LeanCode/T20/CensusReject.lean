import T20.CensusQuick
namespace T20.PackedCensus
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation Finset
noncomputable section

def capDegree (n : Nat) := if n=20 then 7 else if n=19 then 10 else if n=18 then 13 else 20
def capWord (d : Nat) := 2^(5*(d-3))
theorem cap18 : Census.h18.every (fun k => Nat.blt k (capWord 13)) = true := by decide +kernel
theorem cap19 : Census.h19.every (fun k => Nat.blt k (capWord 10)) = true := by decide +kernel
theorem cap20 : Census.h20.every (fun k => Nat.blt k (capWord 7)) = true := by decide +kernel

theorem bounded_degree {G : AdjTable} {d : Nat} (low : 4≤d)
    (h : Census.histogram G < capWord d) (i : Vertex) : Census.degree G i ≤ d := by
  by_contra! excess
  have mem : i ∈ support G := by
    apply mem_support.mpr
    have e : (hood G i).card ≠ 0 := by change Census.degree G i ≠ 0; omega
    obtain ⟨j,hj⟩ := Finset.card_ne_zero.mp e
    exact ⟨j,hood_mem.mp hj⟩
  have sum : Census.degUnit (Census.degree G i) ≤ Census.histogram G :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (Census.degUnit (Census.degree G k))) mem
  have e : capWord d ≤ Census.degUnit (Census.degree G i) :=
    Nat.pow_le_pow_right (by decide) (show 5*(d-3) ≤ 5*(Census.degree G i-4) by omega)
  omega

theorem cap_allowed {n : Nat} {G : AdjTable} (h : Census.histAllowed n (Census.histogram G) = true) (i : Vertex) :
    Census.degree G i ≤ capDegree n := by
  unfold capDegree
  split_ifs with a b c
  · subst n; exact bounded_degree (by decide) (Nat.blt_eq.mp (Census.HistSet.sound cap20 h)) _
  · subst n; exact bounded_degree (by decide) (Nat.blt_eq.mp (Census.HistSet.sound cap19 h)) _
  · subst n; exact bounded_degree (by decide) (Nat.blt_eq.mp (Census.HistSet.sound cap18 h)) _
  · exact Finset.card_le_univ _

def reject (n g p : Nat) := (Nat.blt 0 p && Nat.blt (capDegree n) (fastPop (CAP.slot 24 g ((p-1)%20)))) ||
    !Census.histAllowed n (fastRows g 20)

theorem reject_eq (n g p : Nat) : reject n g p = !Census.histAllowed n (graphHist g) := by
  rw [reject,fastRows_eq,←graphHist]
  cases h : Census.histAllowed n (graphHist g)
  · simp
  rw [graphHist_eq] at h
  have bound := cap_allowed h (vertex (p-1))
  have e : fastPop (CAP.slot 24 g ((p-1)%20)) ≤ capDegree n :=
    (fastPop_eq _).trans_le ((pop_degree g (vertex (p-1))).le.trans bound)
  simp [Bool.not_true,show Nat.blt (capDegree n) (fastPop (CAP.slot 24 g ((p-1)%20))) = false by
    exact Bool.eq_false_iff.mpr (fun h => (Nat.not_lt_of_ge e) (Nat.blt_eq.mp h))]
end
end T20.PackedCensus
