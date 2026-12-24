import T20.V16.Charge
namespace T20.V16
open T20.Inner CaseGeometry
noncomputable section

def FaceEstimate : Prop := ∀ t x y : ℝ,
  (span true).contains t → (span true).contains x → (span true).contains y →
    0 ≤ Bern.det t x y → fullCharge t x y ≤ dataH.slack ⟨true,t⟩ ⟨true,x⟩ ⟨true,y⟩

structure Estimates : Prop where
  zero : Code.sorted dataH false false false
  one : Code.sorted dataH false false true
  two : Code.sorted dataH false true true
  face : FaceEstimate

theorem Estimates.other (h : Estimates) (a b c : Side) (no : ¬(a.e=true ∧ b.e=true ∧ c.e=true)) :
    dataH.Compare a b c := by
  obtain ⟨_ | _,x⟩ := a <;> obtain ⟨_ | _,y⟩ := b <;> obtain ⟨_ | _,z⟩ := c
  · exact h.zero x y z
  · exact h.one x y z
  · exact dataH.compare23 (h.one x z y)
  · exact h.two x y z
  · exact dataH.compare12 (dataH.compare23 (h.one y z x))
  · exact dataH.compare12 (h.two y x z)
  · exact dataH.compare23 (dataH.compare12 (h.two z x y))
  · exact (no ⟨rfl,rfl,rfl⟩).elim

private theorem in_range {t : ℝ} (h : (span true).contains t) :
    t∈Set.Icc (0.2736:ℝ) 0.778 := by
  norm_num [span,Span.contains] at h
  constructor <;> linarith [h.1,h.2]

theorem Estimates.local_prices (h : Estimates) {Y : Config} (F : Faceted Y)
    (hy : admissible Y) (cap : Cap Y F) : Data.LocalBounds dataH Y F (actualCost F) := by
  intro i j k a b
  have ij := a.ne; have jk := b.ne; have ik := (a.trans b).ne
  have p := cap i j ij; have q := cap i k ik; have r := cap j k jk
  have g := Bern.gram_det hy i j k
  by_cases face : flag Y F i j=true ∧ flag Y F i k=true ∧ flag Y F j k=true
  · obtain ⟨u,v,w⟩ := face
    simp only [Side.allowed,tag,u,v,w] at p q r
    have t := pieces (hy.2 i) (hy.2 j) (hy.2 k) (in_range p) (in_range q) (in_range r)
    have s := t.trans (h.face _ _ _ p q r g)
    have e1 : triangle F.mask i j k := ⟨ij,jk,ik.symm,u,w,(F.mask_sym ..).trans v⟩
    have e2 : triangle F.mask i k j := ⟨ik,jk.symm,ij.symm,v,(F.mask_sym ..).trans w,(F.mask_sym ..).trans u⟩
    have e3 : triangle F.mask j k i := ⟨jk,ik.symm,ij,w,(F.mask_sym ..).trans v,u⟩
    simp only [actualCost,shares,sidePrice,if_pos e1,if_pos e2,if_pos e3,tag,u,v,w,
      show product Y k j=product Y j k from real_inner_comm ..,
      show product Y j i=product Y i j from real_inner_comm ..,
      show product Y k i=product Y i k from real_inner_comm ..]
    exact s
  · have n1 : ¬triangle F.mask i j k := fun t =>
      face ⟨t.2.2.2.1,(F.mask_sym ..).trans t.2.2.2.2.2,t.2.2.2.2.1⟩
    have n2 : ¬triangle F.mask i k j := fun t =>
      face ⟨(F.mask_sym ..).trans t.2.2.2.2.2,t.2.2.2.1,(F.mask_sym ..).trans t.2.2.2.2.1⟩
    have n3 : ¬triangle F.mask j k i := fun t =>
      face ⟨t.2.2.2.2.2,(F.mask_sym ..).trans t.2.2.2.2.1,t.2.2.2.1⟩
    simp only [actualCost,shares,sidePrice,if_neg n1,if_neg n2,if_neg n3,zero_add]
    exact h.other _ _ _ face p q r g

theorem Estimates.budget (e : Estimates) {Y : Config} (F : Faceted Y)
    (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (upper : ∀ i,(F.atlas.nbr i).card≤7) (h : OrientedHull F.mask Y) (near : NonedgeBounds F.mask Y) :
    DegreeComparison F :=
  degree_of_local F ha hs hu upper h near
    (e.local_prices F ha (cap_of_domains F ha (h.strong near ha hs hu)))
#print axioms Estimates.budget
end
end T20.V16
