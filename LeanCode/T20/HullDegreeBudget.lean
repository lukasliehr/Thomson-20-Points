import T20.HullSpokeTrial
import T20.GeometryHullSlacks
import T20.CensusHistFinal
import T20.GlobalCounts
namespace T20.CaseGeometry
open Finset GeometryC12Weights
open scoped Classical
noncomputable section

def wedgeCount {Y : Config} (A : Faceted Y) :=
  ∑ i, Nat.choose (A.atlas.nbr i).card 2

theorem wedges {Y : Config} (A : Faceted Y) (r : A.atlas.Regular)
    (total : (∑ i,(A.atlas.nbr i).card)=108) (upper : ∀ i,(A.atlas.nbr i).card≤7) :
    wedgeCount A=240+Hull20.Census.countDegree (Hull20.relation A.atlas) 4+
      Hull20.Census.countDegree (Hull20.relation A.atlas) 7 := by
  let G := Hull20.relation A.atlas
  have sz : (Hull20.support G).card=20 := by rw [Hull20.relation_support r];rfl
  have deg (i : Label) : Hull20.Census.degree G i=(A.atlas.nbr i).card := by
    simp only [G,Hull20.Census.degree,Hull20.relation_hood]
  have bound (i : Label) (_ : i∈Hull20.support G) : 4 ≤ Hull20.Census.degree G i ∧ Hull20.Census.degree G i≤7 :=
    by rw [deg];exact ⟨r.degree i,upper i⟩
  have vertices := Hull20.Census.four_degrees bound (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,sz] at vertices
  have sides := Hull20.Census.four_degrees bound id
  have eq : Hull20.support G=univ := Hull20.relation_support r
  simp only [id_eq,eq,deg,total] at sides
  have wt := Hull20.Census.four_degrees bound (fun d => Nat.choose d 2)
  simp only [eq,deg] at wt
  exact wt.trans (GlobalCounts.hull_histogram vertices.symm sides.symm).2.2

def retainedFace {Y : Config} (A : Faceted Y) (d : A.Half) :=
  let i := d.val.1; let j := d.val.2; let k := A.nextLabel i j
  let a := product Y i j; let b := product Y i k; let c := product Y j k
  defect 0.798 a b c * faceWeight a b c

def retainedEdge {Y : Config} (A : Faceted Y) (d : A.Half) :=
  let i := d.val.1; let j := d.val.2
  let k := A.nextLabel i j; let l := A.nextLabel j i
  let z := (0.778-product Y i j)/(0.778-0.2736)
  let u := chi (product Y i j) (product Y i k) (product Y j k)
  let v := chi (product Y i j) (product Y i l) (product Y j l)
  bank0 z*(u+v)+(bank1 z+bank2 z*(1-z))*(edgeF u+edgeF v)

def retainedSlack {Y : Config} (A : Faceted Y) :=
  ∑ d : A.Half,(retainedFace A d/3+retainedEdge A d/2)

theorem slack_nonnegative {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) : 0 ≤ retainedSlack A := by
  have cap := Faceted.cap798 hy hs hu
  have facial := A.all_faces hy hs hu
  have hh : (0:ℝ) ≤ 0.798 := by norm_num
  apply sum_nonneg
  intro d _
  let i := d.val.1; let j := d.val.2
  let k := A.nextLabel i j; let l := A.nextLabel j i
  have h := A.as_positive hy hh cap facial d
  have p : A.positiveFace i j k := h
  have q : A.positiveFace j i l := A.next_spec (A.positive_exists hy hh cap facial ((A.mask_sym ..).trans p.1.2.2.2.1))
  have t := facial (triangle_in_faces A.mask_sym p.1)
  have v : {i,j,l}∈A.tiles := by
    rw [Finset.insert_comm]
    exact facial (triangle_in_faces A.mask_sym q.1)
  have kl : k≠l := by
    intro e
    have opp := q.2
    have rev : sideMap (Y j) (Y i) (Y l) = -sideMap (Y i) (Y j) (Y l) := by
      rw [side_cyclic (Y l) (Y j) (Y i),side_reverse]
    rw [rev,←e] at opp
    linarith only [opp,p.2]
  have f : 0≤retainedFace A d := tile_slack hy A cap t
  have w : 0≤retainedEdge A d := edge_slack hy hs hu A cap t v p.1.1 p.1.2.2.1.symm p.1.2.1 q.1.2.1 q.1.2.2.1.symm kl
  exact add_nonneg (div_nonneg f (by norm_num)) (div_nonneg w (by norm_num))

def DegreeComparison {Y : Config} (A : Faceted Y) :=
  retainedSlack A + lowerComparison ≤ energy Y + linearEdge*54 + linearWedge*(wedgeCount A:ℝ) + offset

theorem budget_of_comparison {Y : Config} (A : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y≤150.881568334) (upper : ∀ i,(A.atlas.nbr i).card≤7) (valid : DegreeComparison A) :
    Hull20.Census.countDegree (Hull20.relation A.atlas) 4 +
      Hull20.Census.countDegree (Hull20.relation A.atlas) 7 ≤ 5 := by
  obtain ⟨sphere,_,_,total⟩ := A.physical_sphere hy hs hu
  apply GlobalCounts.exceptional_budget (slack_nonnegative A hy hs hu)
  apply retained (M:=54) (W:=(wedgeCount A:ℝ)) hu _ valid
  rw [wedges A sphere.toRegular total upper]
  push_cast
  ring
#print axioms budget_of_comparison
end
end T20.CaseGeometry
