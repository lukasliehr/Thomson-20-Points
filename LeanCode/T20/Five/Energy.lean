import T20.Five.Sorted
import T20.Five.Balance
import T20.Five.Data
import T20.Five.Price
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Five
open T20.Dummy hiding Certificate cls leg leg_one leg_pos cls_two symm
open Valence
theorem reward : 150.905054669 < archive.rewardTotal := by
  norm_num [Certificate.rewardTotal,Fin.sum_univ_succ,Certificate.groupCount,archive,Case]

namespace Certificate
variable (D : Certificate) (X : Family)
theorem mixed_bound (hv : D.Valid) (ha : Good X) (hd : D.domain X)
    {i j k : I} (h : i < j) (g : j < k) :
    rootMixed (D.corrected X) i j k ≤
      D.mixed (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  have ht : ∀ i j k, i ≠ j → i ≠ k → D.corrected X i j k ≤
      D.term (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) :=
    fun _ _ _ hi hj => D.approx_term X hv ha hd hi hj
  have hn := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (ht i j k h.ne (h.trans g).ne) (ht i k j (h.trans g).ne h.ne))
      (ht j i k h.ne' g.ne)) (ht j k i g.ne h.ne'))
    (ht k i j (h.trans g).ne' g.ne')) (ht k j i g.ne' (h.trans g).ne')
  simpa only [rootMixed, mixed, show gram X j i = gram X i j from real_inner_comm _ _,
    show gram X k i = gram X i k from real_inner_comm _ _,
    show gram X k j = gram X j k from real_inner_comm _ _] using hn

theorem claim (classed : Classified X) (hv : D.Valid) (ha : Good X) (hd : D.domain X)

    (i j k : I) (h : i < j) (g : j < k) :
    D.bound i j k + rootMixed (D.corrected X) i j k ≤
      shares (D.distributed X) i j k + 0 := by
  have hs := D.on_sorted X hv ha hd classed h g
  have hm := D.mixed_bound X hv ha hd h g
  unfold slack at hs
  change D.constant _ _ _ + _ ≤
    D.share (cls i) (cls j) (cls k) (gram X i j) +
    D.share (cls i) (cls k) (cls j) (gram X i k) +
    D.share (cls j) (cls k) (cls i) (gram X j k) + 0
  linarith only [hs,hm]

theorem bound_energy {Y : Config} (ha : admissible Y) (hs : stationary Y) {n : V} (hn : ‖n‖=1)
    (realCap : ∀i j,i≠j → Separation.gram Y i j≤0.778) (auxCap : ∀ i,⟪n,Y i⟫≤D.h)
    (hc : Classified (extend Y n)) (hv : D.Valid) : D.rewardTotal ≤ T20.energy Y := by
  let X := extend Y n
  have good := good_extend ha hn hv.height.2 auxCap
  have dom := D.domain_extend auxCap realCap
  have hp (i j : I) (h : i<j) : shareSum (D.distributed X) i j+rootPair (D.corrected X) i j+D.zpair X i j ≤ pairEnergy X i j+0+0 := by
    rw [D.share_total X h]
    linarith only [D.radial_le X hv good dom h]
  have H := account (Y:=X) (D.distributed X) (rootMixed (D.corrected X)) (D.bound) (fun _ _ _=>0)
    (rootPair (D.corrected X)) (D.zpair X) (fun _ _=>0) (fun _ _=>0) (rootConst (D.corrected X)) 0
    (corrected_pos ha hs n hn (D.roots X) (D.weights X)) (D.zone_pos X good) hp (D.claim X hc hv good dom)
  simpa only [D.income,D.zero,show pairs (fun _ _=>0)=0 by simp [pairs],show triples (fun _ _ _=>0)=0 by simp [triples],
    sub_zero,add_zero,X,energy_extend] using H
#print axioms bound_energy
end Certificate
end T20.Five
