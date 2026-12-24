import T20.Rank.Archive
import T20.Rank.MeetAll
namespace T20.Rank
open FaceQueue
noncomputable section
def graphId (f : Fin 5) : Fin 2 := if f=0 ∨ f=2 ∨ f=4 then 0 else 1
def PricedCase (t : Fin 2) (a : Bins) : Prop :=
  ∃ (f : Fin 5) (j : Nat), graphId f=t ∧ BoundRequest f j ∧ Fits a (domain (rawEntry f j))

private theorem makeCase {t : Fin 2} {f : Fin 5} {j} {a : Bins} (idx : graphId f=t) (hj : j<eventCount f)
    (pc : priced (rawEntry f j)) (ft : Fits a (domain (rawEntry f j))) : PricedCase t a :=
  ⟨f,j,idx,request_bound hj (accepted f j hj) pc,ft⟩

private theorem before_tree (t : Fin 2) (a : Bins) (na : ¬PricedCase t a) (nb : ¬PricedCase t (twin t a)) :
    Fits a (preBox t) ∧ Fits (twin t a) (preBox t) := by
  apply prefix_survives
  intro j hj
  have idx : graphId (pf t)=t := by fin_cases t <;> rfl
  have pc : priced (rawEntry (pf t) j) := Or.inl (prefix_flow t ⟨j,hj⟩).2.1
  exact ⟨fun h => na (makeCase idx hj pc h), fun h => nb (makeCase idx hj pc h)⟩

private theorem open4 (a : Bins) (atRoot : Fits a (preBox 0)) (no : ¬PricedCase 0 a) :
    ∃ p : Fin 96, Fits a (openBox p) := by
  obtain ⟨k,_,hk,h⟩ := walk_sound 2 a _ 0 _ main4 ⟨_,List.mem_cons_self,atRoot⟩
  rcases h with ⟨o,h⟩ | ⟨p,h⟩
  · exact decode_open (by simpa using hk) o h
  · exact (no (makeCase (by decide : graphId 2=0) (by simpa using hk) p h)).elim

private theorem extra4 (a : Bins) (r : Fin 68) (fit : Fits a (intersectionAt r).2.2) : PricedCase 0 a := by
  obtain ⟨lt,le,walked⟩ := extra_trees r
  obtain ⟨k,_,hk,h⟩ := walk_sound 4 a _ _ _ walked ⟨_,List.mem_cons_self,fit⟩
  have bound : k<eventCount 4 := by omega
  rcases h with ⟨op,_⟩|⟨p,h⟩
  · exact (extra4_closed ⟨k,bound⟩ op).elim
  · exact makeCase (by decide : graphId 4=0) bound p h

theorem bin_cover (t : Fin 2) (a : Bins) : PricedCase t a ∨ PricedCase t (twin t a) := by
  classical
  by_contra! bad
  have bs := before_tree t a bad.1 bad.2
  fin_cases t
  · obtain ⟨i,hi⟩ := open4 a bs.1 bad.1
    obtain ⟨j,hj⟩ := open4 (twin 0 a) bs.2 bad.2
    by_cases h : i≤j
    · obtain ⟨r,hr⟩ := intersection i j (all_meets i j h) a hi hj
      exact bad.1 (extra4 a r hr)
    · have hi' : Fits (twin 0 (twin 0 a)) (openBox i) := by simpa only [twin,Function.comp_def,invol] using hi
      obtain ⟨r,hr⟩ := intersection j i (all_meets j i (le_of_not_ge h)) (twin 0 a) hj hi'
      exact bad.2 (extra4 _ r hr)
  · obtain ⟨k,_,hk,h⟩ := walk_sound 3 a _ 0 _ base5 ⟨_,List.mem_cons_self,bs.1⟩
    have bound : k<eventCount 3 := by simpa using hk
    rcases h with ⟨op,_⟩|⟨p,h⟩
    · exact main5_closed ⟨k,bound⟩ op
    · exact bad.1 (makeCase (by decide : graphId 3=1) bound p h)
#print axioms bin_cover
end
end T20.Rank
