import T20.Five.Terms
open scoped RealInnerProductSpace
namespace T20.Five
open T20.Dummy (I Family gram Good lower)
open T20.Valence
noncomputable section

def Classified (X : Family) : Prop :=
  ∀ (i : I), i≠0 → if i.val≤5 then 0.79≤gram X 0 i else gram X 0 i≤0.79

namespace Certificate
variable (D : Certificate) (X : Family)
theorem side {i j : I} (hv : D.Valid) (ha : Good X) (hd : D.domain X)
    (classed : Classified X) (hij : i<j) :
    (Five.span (edge (cls i) (cls j))).contains (gram X i j) := by
  have hj : j≠0 := (Fin.zero_le _ |>.trans_lt hij).ne'
  have p := hd i j hij.ne
  have l := lower ha i j
  by_cases hi : i=0
  · subst i
    rw [if_pos (.inl rfl),hv.top] at p
    have h := classed j hj
    by_cases k : j.val≤5
    · rw [if_pos k] at h
      norm_num [Five.span,edge,cls,hj,k,Span.contains]
      constructor <;> linarith only [p,h]
    · rw [if_neg k] at h
      norm_num [Five.span,edge,cls,hj,k,Span.contains]
      constructor <;> linarith only [l,h]
  · simp only [hi,hj,or_false,if_false] at p
    have eq : edge (cls i) (cls j)=2 := by simp [edge,cls_two,hi,hj]
    rw [eq,show Five.span 2=⟨-100000,77800⟩ by rfl]
    norm_num [Span.contains]
    constructor <;> linarith only [l,p]

theorem ordinary {a b c : Cl} (ha : a≠2) (hb : b≠2) (hc : c≠2) (u v w : ℝ) :
    D.slack a b c u v w=D.slack 1 1 1 u v w := by
  simp only [slack,share,basic,mixed,term,force,absWeight,angular,constant,cas,
    Valence.Data.amp,Valence.Data.column,Valence.Data.weight,Valence.Data.directed,
    ha,hb,hc,show (1:Cl)≠2 by decide,ite_false,or_false]

theorem on_sorted (hv : D.Valid) (ha : Good X) (hd : D.domain X) (classed : Classified X)
    {i j k : I} (hij : i<j) (hjk : j<k) :
    0≤D.slack (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  have hj : j≠0 := (Fin.zero_le _ |>.trans_lt hij).ne'
  have hk : k≠0 := (Fin.zero_le _ |>.trans_lt hjk).ne'
  have h : D.Checked (cls i) (cls j) (cls k) := by
    by_cases hi : i=0
    · by_cases a : j.val≤5
      · by_cases b : k.val≤5
        · simpa [cls,hi,hj,hk,a,b] using hv.near
        · simpa [cls,hi,hj,hk,a,b] using hv.across
      · have b : ¬k.val≤5 := fun p => a (le_trans (Fin.le_def.mp hjk.le) p)
        simpa [cls,hi,hj,hk,a,b] using hv.far
    · have a := mt cls_two.mp hi
      have b := mt cls_two.mp hj
      have c := mt cls_two.mp hk
      simpa only [Checked,D.ordinary a b c,edge,a,b,c,show (1:Cl)≠2 by decide,if_false] using hv.ordinary
  exact h _ _ _ (ha.2 i) (ha.2 j) (ha.2 k) (D.side X hv ha hd classed hij)
    (D.side X hv ha hd classed (hij.trans hjk)) (D.side X hv ha hd classed hjk)
#print axioms on_sorted
end Certificate
end
end T20.Five
