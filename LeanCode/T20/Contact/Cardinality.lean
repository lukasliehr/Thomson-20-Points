import T20.Contact.Taxes
import T20.HullContactCount
namespace T20.Counts
open T20.Inner Finset T20.CaseGeometry.Contact
open scoped Classical
noncomputable section

theorem flag_edge {Y : Config} {i j : I} (ij : i≠j) :
    flag Y i j=true ↔ ({i,j}:SetOfLabels)∈graph Y := by
  rw [flag_iff, graph_edge Y ij]
  exact ⟨And.right,fun t => ⟨ij,t⟩⟩

private theorem reverse (a b : I) : ({a,b}:SetOfLabels)={b,a} := by ext; simp [or_comm]
def edges (Y : Config) := (univ : Finset (I × I)).filter fun p => p.1<p.2 ∧ flag Y p.1 p.2=true

theorem edges_card (Y : Config) : (edges Y).card=(graph Y).card := by
  unfold edges
  apply card_bij (fun p _ => ({p.1,p.2}:SetOfLabels))
  · intro p h
    have r := (mem_filter.mp h).2
    exact (flag_edge r.1.ne).mp r.2
  · rintro ⟨i,j⟩ p ⟨k,l⟩ q h
    have a : i<j := (mem_filter.mp p).2.1
    have b : k<l := (mem_filter.mp q).2.1
    change ({i,j}:SetOfLabels)={k,l} at h
    have m : i∈({k,l}:SetOfLabels) := h ▸ (show i∈({i,j}:SetOfLabels) by simp)
    have n : j∈({k,l}:SetOfLabels) := h ▸ (show j∈({i,j}:SetOfLabels) by simp)
    simp at m n
    grind
  · intro e he
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp he).1).2
    rcases lt_or_gt_of_ne ij with a|a
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,a,(flag_edge ij).mpr he⟩,rfl⟩
    · rw [reverse i j] at he ⊢
      exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,a,(flag_edge ij.symm).mpr he⟩,rfl⟩

theorem pairs_edges (Y : Config) : pairs (contact Y) = ((graph Y).card:ℝ) := by
  have t (i j : I) : contact Y i j=if flag Y i j then 1 else 0 := by
    unfold contact bit tag; cases flag Y i j <;> simp
  rw [←edges_card,edges,card_filter,Nat.cast_sum]
  rw [pairs,←Fintype.sum_prod_type' (fun i j : I => if i<j then contact Y i j else 0)]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [t,ite_and,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

def hasTriangle (Y : Config) (i j k : I) :=
  flag Y i j=true ∧ flag Y i k=true ∧ flag Y j k=true
def triangles (Y : Config) := (univ : Finset (I × I × I)).filter fun p =>
  p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ hasTriangle Y p.1 p.2.1 p.2.2

theorem triangle_iff {Y : Config} {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    hasTriangle Y i j k ↔ ({i,j,k}:SetOfLabels)∈cliques (graph Y) := by
  have rr : ({i,j,k}:SetOfLabels).powersetCard 2 = ({{i,j},{i,k},{j,k}}:Family) := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_powersetCard,ij,ik,jk]
    · have ne {a b c : I} (ab : a≠b) (bc : b≠c) : ({a,b}:SetOfLabels)≠{a,c} := by
        intro h
        have t : b∈({a,c}:SetOfLabels) := h ▸ (show b∈({a,b}:SetOfLabels) by simp)
        simp [ab.symm,bc] at t
      have ne1 := ne ij jk
      have ne2 : ({i,j}:SetOfLabels)≠{j,k} := by rw [reverse i j];exact ne ij.symm ik
      have ne3 : ({i,k}:SetOfLabels)≠{j,k} := by rw [reverse i k,reverse j k];exact ne ik.symm ij
      rw [card_powersetCard,show ({i,j,k}:SetOfLabels).card=3 by simp [ij,ik,jk]]
      simp [ne1,ne2,ne3];try decide
  rw [hasTriangle,flag_edge ij,flag_edge ik,flag_edge jk,cliques,mem_filter,rr]
  simp [insert_subset_iff,mem_powersetCard,ij,ik,jk]

theorem triangles_card (Y : Config) : (triangles Y).card=(cliques (graph Y)).card := by
  apply card_bij (fun p _ => ({p.1,p.2.1,p.2.2}:SetOfLabels))
  · intro p h
    obtain ⟨a,b,c⟩ := (mem_filter.mp h).2
    exact (triangle_iff a.ne (a.trans b).ne b.ne).mp c
  · rintro ⟨i,j,k⟩ p ⟨l,m,n⟩ q h
    have a : i<j := (mem_filter.mp p).2.1
    have b : j<k := (mem_filter.mp p).2.2.1
    have c : l < m := (mem_filter.mp q).2.1
    have d : m < n := (mem_filter.mp q).2.2.1
    change ({i,j,k}:SetOfLabels)={l,m,n} at h
    have mem (x : I) (w : x∈({i,j,k}:SetOfLabels)) : x=l ∨ x=m ∨ x=n := by rw [h] at w; simpa using w
    have u := mem i (by simp)
    have v := mem j (by simp)
    have w := mem k (by simp)
    grind
  · intro s h
    have mk (i j k : I) (a : i<j) (b : j<k) (e : ({i,j,k}:SetOfLabels)=s) :
        ∃ p,∃ _ : p∈triangles Y, ({p.1,p.2.1,p.2.2}:SetOfLabels)=s :=
      ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,a,b,(triangle_iff a.ne (a.trans b).ne b.ne).mpr (e.symm ▸ h)⟩,e⟩
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp (mem_filter.mp h).1).2
    rcases lt_or_gt_of_ne ij with a|a <;> rcases lt_or_gt_of_ne ik with b|b <;> rcases lt_or_gt_of_ne jk with c|c
    · exact mk i j k a c rfl
    · exact mk i k j b c (by ext; simp;tauto)
    · exact False.elim ((a.trans c).asymm b)
    · exact mk k i j b a (by ext; simp;tauto)
    · exact mk j i k a b (by ext; simp;tauto)
    · exact False.elim ((a.trans b).asymm c)
    · exact mk j k i c b (by ext; simp;tauto)
    · exact mk k j i c a (by ext; simp;tauto)
#print axioms triangles_card
end
end T20.Counts
