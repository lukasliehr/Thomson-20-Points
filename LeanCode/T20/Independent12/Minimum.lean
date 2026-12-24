import T20.CensusPermitted
import T20.CensusExhaustionLink

noncomputable section
namespace T20.Hull20
open Finset
variable {G : AdjTable}

theorem Mesh.preferred (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v a b, Contractible G u v a b ∧ (hood G u).card ≤ 5 ∧ ∀ i ∈ support G, (hood G u).card ≤ (hood G i).card := by
  obtain ⟨x,hx,lo⟩ := exists_min_image (support G) (fun i => (hood G i).card)
    (card_pos.mp (by omega))
  have deg : (hood G x).card ≤ 5 := by
    by_contra h
    have le := sum_le_sum (s := support G)
      (fun i hi => show 6 ≤ (hood G i).card from le_trans (by omega) (lo i hi))
    rw [sum_const,smul_eq_mul] at le
    omega
  obtain ⟨y,xy⟩ := mem_support.mp hx
  by_contra hbad
  have bad (i) (e : G x i = true) : ¬ Mesh.Good G x i :=
    fun h => let ⟨a,b,c⟩ := m.contract_of_good h; hbad ⟨x,i,a,b,c,deg,lo⟩
  have non : ¬(∀ i j, i ≠ y → j ≠ x → G x i = true → G y i = false →
      G x j = false → G y j = true → G i j = false) := fun k => bad y xy ⟨xy,k⟩
  push Not at non
  obtain ⟨w,z,wy,zx,xw,yw,xz,yz,nw⟩ := non
  have q : Square G x y z w :=
    ⟨xy,yz,m.rev (Bool.eq_true_of_not_eq_false nw),m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨a,b,r,ya,wa,by',bw⟩ := q.spoke m sup sep deg bad
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have dl := lo a (m.vertex r.b)
  rw [ea,q.size m] at dl
  exact (not_le.mpr hn) (orbit_six m sup q r ya wa by' bw dl)

#print axioms Mesh.preferred
end T20.Hull20

namespace T20.Hull20.Census
open Finset
noncomputable def minimumTest (n : Nat) (keep : Nat → Bool) (h : Nat) := takeDeg h 4 n fun x a =>
  if x=4 ∨ (x=5 ∧ multiplicity h 4 = 0) then
    takeDeg a x n fun y b =>
    if x+y-4<n-1 then takeDeg b 5 n fun s c => takeDeg c s n fun t e =>
      let parent := e+degUnit (s-1)+degUnit (t-1)+degUnit (x+y-4)
      if multiplicity parent (n-1)=0 then keep parent else true
    else true
  else true

theorem minimumTest_sound {n h x y s t : Nat} {keep : Nat → Bool} (ok : minimumTest n keep h = true)
    (minimum : x=4 ∨ (x=5 ∧ multiplicity h 4 = 0)) (xx : 4≤x ∧ x<n ∧ multiplicity h x ≠ 0) (yy : x≤y ∧ y<n ∧ multiplicity (h-degUnit x) y ≠ 0)
    (ss : 5 ≤ s ∧ s < n ∧ multiplicity (h-degUnit x-degUnit y) s ≠ 0)
    (tt : s ≤ t ∧ t < n ∧ multiplicity (h-degUnit x-degUnit y-degUnit s) t ≠ 0)
    (merged : x+y-4<n-1) :
    let parent := h-degUnit x-degUnit y-degUnit s-degUnit t+degUnit (s-1)+degUnit (t-1)+degUnit (x+y-4)
    multiplicity parent (n-1)=0 → keep parent = true := by
  intro parent maxDeg
  have hx := takeDeg_at ok xx.2.1 xx.1 xx.2.2
  simp only [if_pos minimum] at hx
  have hy := takeDeg_at hx yy.2.1 yy.1 yy.2.2
  simp only [if_pos merged] at hy
  have hs := takeDeg_at hy ss.2.1 ss.1 ss.2.2
  have ht := takeDeg_at hs tt.2.1 tt.1 tt.2.2
  change (if multiplicity parent (n-1)=0 then keep parent else true) = true at ht
  rw [if_pos maxDeg] at ht
  exact ht
theorem preferred_allowed {G : AdjTable} {u v a b : Vertex}
    (h : Contractible G u v a b) (m : Mesh G)
    (small : degree G u ≤ 5) (lo : ∀ i ∈ support G, degree G u ≤ degree G i)
    {n : Nat} (hn : 7 ≤ n) (size : (support G).card = n)
    {keep : Nat → Bool} (ok : minimumTest n keep (histogram G) = true) :
    keep (histogram (merge G u v)) = true := by
  classical
  let d := degree G
  let S := ((support G).erase v).erase u
  let M := merge G u v
  have hn20 : n ≤ 20 := size ▸ card_le_univ (support G)
  have lt (i) (p : i ∈ support G) : d i < n := (degree_lt m i p).trans_eq size
  have hd (i) (p : i ∈ support G) : d i < 20 := (lt i p).trans_le hn20
  have us : u ∈ support G := mem_support.mpr ⟨v,h.edge⟩
  have vs : v ∈ support G := mem_support.mpr ⟨u,(h.sym _ _).trans h.edge⟩
  have mem (i) (e : i=a ∨ i=b) : i ∈ S :=
    let ⟨iu,iv,ui,_⟩ := h.marker e
    mem_erase.mpr ⟨iu,mem_erase.mpr ⟨iv,mem_support.mpr ⟨u,(h.sym _ _).trans ui⟩⟩⟩
  have sub : S ⊆ support G := (erase_subset _ _).trans (erase_subset _ _)
  have ha := mem a (Or.inl rfl)
  have hb := mem b (Or.inr rfl)
  obtain ⟨x,y,xy,occ,hx,hy,eqxy⟩ := erase_two hd vs us h.distinct.symm
  obtain ⟨s,t,st,marks,hs,ht,eqst⟩ := erase_two (fun i hi => hd i (sub hi)) ha hb h.ab
  have sumxy : x+y=d u+d v := by rcases occ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have bound : 4 ≤ x ∧ x<n ∧ y<n := by
    have h1 := m.min u us
    have h2 := m.min v vs
    change 4 ≤ d u at h1
    change 4 ≤ d v at h2
    rcases occ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,lt _ (by assumption),lt _ (by assumption)⟩
  have ends : 5 ≤ s ∧ s<n ∧ t<n := by
    have ha' := (h.common a).mpr (Or.inl rfl)
    have hb' := (h.common b).mpr (Or.inr rfl)
    have h1 : 5 ≤ d a := h.common_degree m ha'.1 ha'.2
    have h2 : 5 ≤ d b := h.common_degree m hb'.1 hb'.2
    rcases marks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,lt _ (sub (by assumption)),lt _ (sub (by assumption))⟩
  have pm := h.merge_mesh m
  have sz : (support M).card = n-1 := by rw [h.merge_support,card_erase_of_mem vs,size]
  have mu : u ∈ support M := mem_support.mpr ⟨a,h.mark_a⟩
  have dxy : degree M u = x+y-4 := by rw [sumxy]; exact Nat.eq_sub_of_add_eq h.head_size
  have sm : x+y-4 < n-1 := dxy ▸ (degree_lt pm u mu).trans_eq sz
  have first : x = d u := by
    have vmin : d u ≤ d v := lo v vs
    rcases occ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have minimum : x=4 ∨ (x=5 ∧ multiplicity (histogram G) 4 = 0) := by
    change d u ≤ 5 at small
    by_cases e : x = 4
    · exact Or.inl e
    · refine Or.inr ⟨by omega,?_⟩
      rw [histogram, mult_degreeSum _ _ hd (by decide)]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨p,he⟩ := mem_filter.mp hi
      have min : d u ≤ d i := lo i p
      change d i - 4 = 4 - 4 at he
      omega
  have parent := minimumTest_sound ok (x:=x) (y:=y) (s:=s) (t:=t) minimum
    ⟨bound.1,bound.2.1,hx⟩ ⟨xy,bound.2.2,hy⟩
    ⟨ends.1,ends.2.1,by change multiplicity (degreeSum _ d - _ - _) s ≠ 0; rw [eqxy]; exact hs⟩
    ⟨st,ends.2.2,by change multiplicity (degreeSum _ d - _ - _ - _) t ≠ 0; rw [eqxy]; exact ht⟩ sm
  have eq : histogram G - degUnit x - degUnit y - degUnit s - degUnit t + degUnit (s-1) +
      degUnit (t-1) + degUnit (x+y-4) = histogram M := by
    change degreeSum _ d - _ - _ - _ - _ + _ + _ + _ = _
    rw [eqxy,eqst,histogram_change h,sumxy]
    rcases marks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp only [d,S] <;> ac_rfl
  dsimp only at parent
  rw [eq] at parent
  apply parent
  rw [histogram,mult_degreeSum _ _ (fun i p => (degree_lt pm i p).trans_le (Finset.card_le_univ _)) (by omega)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨p,he⟩ := mem_filter.mp hi
  have l := (degree_lt pm i p).trans_eq sz
  omega

#print axioms preferred_allowed
end T20.Hull20.Census
