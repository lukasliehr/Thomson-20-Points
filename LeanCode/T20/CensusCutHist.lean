import T20.CensusAbstractDelta
namespace T20.PackedCensus.Abstract
open T20.Hull20 Finset
noncomputable section

def proposal (h d x y m : Nat) :=
   h - Census.degUnit d - Census.degUnit x - Census.degUnit y +
     Census.degUnit (x+1) + Census.degUnit (y+1) + Census.degUnit (m+3) + Census.degUnit (d+1-m)
def Possible (n h d : Nat) := ∃ x y m : Nat,
    4 ≤ x ∧ x<n ∧ 4 ≤ y ∧ y<n ∧ 0 < m ∧ m+3 ≤ d ∧
    Census.multiplicity (h-Census.degUnit d) x ≠ 0 ∧
    Census.multiplicity (h-Census.degUnit d-Census.degUnit x) y ≠ 0 ∧
    Census.histAllowed (n+1) (proposal h d x y m)=true

theorem hist_all (G : AdjTable) : Census.histogram G = ∑ k, unitOrZero (Census.degree G k) := by
  classical
  unfold Census.histogram Census.degreeSum support
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  have e : Census.degree G i ≠ 0 ↔ ∃ j, G i j=true := by simp [Census.degree,hood,Finset.card_ne_zero]
  by_cases h : Census.degree G i=0
  · simp [unitOrZero,h,mt e.mpr (not_not.mpr h)]
  · simp [unitOrZero,h,e.mp h]

theorem arc_size {G : AdjTable} {i a b : Vertex} {C : Vertex → Bool} (h : ActiveCut G i a b C) :
    0 < (moved G i a b C).card ∧ (moved G i a b C).card+3 ≤ Census.degree G i := by
  obtain ⟨ia,ib,ab,_,_,⟨t,it,ta,tb,ct⟩,z,iz,za,zb,cz⟩ := h
  let M := moved G i a b C
  have mt : t ∈ M := by simp [M,mem_moved,innerArc,it,ta,tb,ct]
  have nz : z ∉ M := by simp [M,mem_moved,innerArc,cz]
  have sub : insert a (insert b (insert z M)) ⊆ hood G i :=
    insert_subset (hood_mem.mpr ia) (insert_subset (hood_mem.mpr ib) (insert_subset (hood_mem.mpr iz) (within _ _ _ _ _)))
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [ab,Ne.symm za,M,not_move_a]),
    card_insert_of_notMem (by simp [Ne.symm zb,M,not_move_b]),card_insert_of_notMem nz] at le
  exact ⟨card_pos.mpr ⟨_,mt⟩,le⟩

theorem possible_of_cut {G H : AdjTable} {f i a b : Vertex} {C : Vertex → Bool} {n : Nat}
    (nf : f.val=n) (hn : n<20) (iv : i≠f)
    (sym : ∀ k j,G k j=G j k) (loop : ∀ k,G k k=false) (dead : ∀ k,G k f=false)
    (bounds : ∀ k ∈ support G, 4 ≤ Census.degree G k ∧ Census.degree G k < n)
    (cut : ActiveCut G i a b C) (iso : Same (N G f i a b C) H)
    (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    Possible n (Census.histogram G) (Census.degree G i) := by
  classical
  let M := moved G i a b C
  let K := N G f i a b C
  let d := Census.degree G
  let e := Census.degree K
  have ab := cut.2.2.1
  have ia : i≠a := fun he => Bool.false_ne_true ((loop i).symm.trans (he ▸ cut.1))
  have ib : i≠b := fun he => Bool.false_ne_true ((loop i).symm.trans (he ▸ cut.2.1))
  have af : a≠f := fun he => Bool.false_ne_true ((dead i).symm.trans (he ▸ cut.1))
  have bf : b≠f := fun he => Bool.false_ne_true ((dead i).symm.trans (he ▸ cut.2.1))
  have si : i∈support G := mem_support.mpr ⟨a,cut.1⟩
  have sa : a∈support G := mem_support.mpr ⟨i,(sym a i).trans cut.1⟩
  have sb : b∈support G := mem_support.mpr ⟨i,(sym b i).trans cut.2.1⟩
  have ha := mem_erase.mpr ⟨ia.symm,sa⟩
  have hb := mem_erase.mpr ⟨ab.symm,mem_erase.mpr ⟨ib.symm,sb⟩⟩
  have oldf : d f=0 := by simp [d,Census.degree,hood,fun j => (sym f j).trans (dead j)]
  have ef : e f=M.card+3 := fresh_degree ab ia ib (loop i)
  have ei : e i=d i+1-M.card := center_degree iv (dead i)
  have ea : e a=d a+1 := end_degree (Or.inl rfl) ia.symm af (dead a)
  have eb : e b=d b+1 := end_degree (Or.inr rfl) ib.symm bf (dead b)
  have sz := arc_size cut
  have oth (j) (ji : j≠i) (jf : j≠f) (ja : j≠a) (jb : j≠b) :
      unitOrZero (d j)=unitOrZero (e j) := congrArg unitOrZero (outside_degree sym iv ji jf ja jb (dead j)).symm
  have eq := sum_four iv ia ib af.symm bf.symm ab oth
  have c0 := Census.degreeSum_erase_add (d:=d) si
  have c1 := Census.degreeSum_erase_add (d:=d) ha
  have c2 := Census.degreeSum_erase_add (d:=d) hb
  have nonneg : Census.degUnit (d i)+Census.degUnit (d a)+Census.degUnit (d b) ≤ Census.histogram G := by
    change _ ≤ Census.degreeSum (support G) d
    omega
  have di : 4≤d i := (bounds i si).1
  have da : 4≤d a := (bounds a sa).1
  have db : 4≤d b := (bounds b sb).1
  have me : M.card+3≤d i := sz.2
  have posI : 0 < d i+1-M.card := by omega
  have delta : proposal (Census.histogram G) (d i) (d a) (d b) M.card = Census.histogram K := by
    change (∑ j, unitOrZero (d j)) + unitOrZero (e i) + unitOrZero (e f) + unitOrZero (e a) + unitOrZero (e b) =
      (∑ j, unitOrZero (e j)) + unitOrZero (d i) + unitOrZero (d f) + unitOrZero (d a) + unitOrZero (d b) at eq
    rw [show (∑ j,unitOrZero (d j))=Census.histogram G from (hist_all G).symm,
        show (∑ j,unitOrZero (e j))=Census.histogram K from (hist_all K).symm,ei,ef,ea,eb,oldf] at eq
    simp only [unitOrZero,if_neg (by omega : d i≠0),if_neg (by omega : d a≠0),if_neg (by omega : d b≠0),
      if_neg posI.ne',if_pos rfl,ite_true,if_neg (by omega : M.card+3≠0),if_neg (by omega : d a+1≠0),
      if_neg (by omega : d b+1≠0),Nat.add_zero] at eq
    unfold proposal
    omega
  refine ⟨d a,d b,M.card,da,(bounds a sa).2,db,(bounds b sb).2,sz.1,sz.2,?_,?_,?_⟩
  · change Census.multiplicity (Census.degreeSum _ d - _) _ ≠ 0
    rw [Census.removeUnit si]
    exact Census.present (fun j hj => (bounds _ (mem_of_mem_erase hj)).2.trans hn) ha
  · change Census.multiplicity (Census.degreeSum _ d - _ - _) _ ≠ 0
    rw [Census.removeUnit si,Census.removeUnit ha]
    exact Census.present (fun j hj => (bounds _ (mem_of_mem_erase (mem_of_mem_erase hj))).2.trans hn) hb
  · rw [delta,histogram_invariant iso]
    exact keep
end
end T20.PackedCensus.Abstract
