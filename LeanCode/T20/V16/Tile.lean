import T20.V16.Budget
namespace T20.V16
open T20.Inner Finset CaseGeometry GeometryC12Weights
open scoped Classical
noncomputable section

def facePart (t x y : ℝ) := defect 0.798 t x y * faceWeight t x y / 3
def tiltPart (t x y : ℝ) :=
  let z := (0.778-t)/(0.778-0.2736)
  bank0 z * chi t x y + (bank1 z+bank2 z*(1-z)) * edgeF (chi t x y)
def piece (t x y : ℝ) := facePart t x y + tiltPart t x y

theorem face_flip (t x y : ℝ) : facePart t x y = facePart t y x := by
  unfold facePart
  rw [show defect 0.798 t x y = defect 0.798 t y x by unfold defect;ring,
    show faceWeight t x y = faceWeight t y x by unfold faceWeight;ring]

theorem face_turn (t x y : ℝ) : facePart t x y = facePart x y t := by
  unfold facePart
  rw [show defect 0.798 t x y = defect 0.798 x y t by unfold defect;ring,
    show faceWeight t x y = faceWeight x y t by unfold faceWeight;ring]

theorem tilt_flip (t x y : ℝ) : tiltPart t x y=tiltPart t y x := by
  simp only [tiltPart,show chi t x y=chi t y x by unfold chi;rw [mul_comm,sub_right_comm]]

theorem piece_flip (t x y : ℝ) : piece t x y=piece t y x := by
  rw [piece,face_flip,tilt_flip,piece]

variable (Y : Config) (F : Faceted Y)
def sidePrice (i j k : I) :=
  if triangle F.mask i j k then piece (product Y i j) (product Y i k) (product Y j k) else 0
def hand (i j : I) :=
  let a := product Y i j
  let b := product Y i (F.nextLabel i j)
  let c := product Y j (F.nextLabel i j)
  let d := product Y i (F.nextLabel j i)
  let e := product Y j (F.nextLabel j i)
  facePart a b c+(tiltPart a b c+tiltPart a d e)/2
def directed (i j : I) := if adjacent F.mask i j=true then hand Y F i j else 0

theorem hand_eq (d : F.Half) : hand Y F d.val.1 d.val.2 = retainedFace F d/3+retainedEdge F d/2 := by
  simp only [hand,retainedFace,retainedEdge,tiltPart,facePart]
  ring

theorem retained_sum : retainedSlack F = ∑ i,∑ j,directed Y F i j := by
  let f : I × I → ℝ := fun p => hand Y F p.1 p.2
  let S := univ.filter (fun p : I × I => adjacent F.mask p.1 p.2=true)
  have h : ∑ d:F.Half,f d.val = ∑ p∈S,f p := by
    symm
    exact Finset.sum_subtype S (fun p => by simp [S];rfl) f
  have e : retainedSlack F=∑ d:F.Half,f d.val := sum_congr rfl (fun d _ => (hand_eq Y F d).symm)
  rw [e,h]
  simp only [S,sum_filter,Fintype.sum_prod_type, directed,f]

theorem sides (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (i j : I) (e : adjacent F.mask i j=true) :
    univ.filter (triangle F.mask i j) = {F.nextLabel i j,F.nextLabel j i} ∧
    F.nextLabel i j ≠ F.nextLabel j i := by
  have cap := Faceted.cap798 hy hs hu
  have facial := F.all_faces hy hs hu
  have hh : (0:ℝ) ≤ 0.798 := by norm_num
  have p := F.next_spec (F.positive_exists hy hh cap facial e)
  have q := F.next_spec (F.positive_exists hy hh cap facial ((F.mask_sym ..).trans e))
  have ne : F.nextLabel i j≠F.nextLabel j i := by
    intro r
    have opp := q.2
    have rev : sideMap (Y j) (Y i) (Y (F.nextLabel j i)) = -sideMap (Y i) (Y j) (Y (F.nextLabel j i)) := by
      rw [side_cyclic (Y (F.nextLabel j i)) (Y j) (Y i),side_reverse]
    rw [rev,←r] at opp
    linarith only [opp,p.2]
  refine ⟨Eq.symm (eq_of_subset_of_card_le ?_ ?_),ne⟩
  · apply insert_subset (mem_filter.mpr ⟨mem_univ _,p.1⟩)
    apply singleton_subset_iff.mpr
    apply mem_filter.mpr
    obtain ⟨a,b,c,_,d,f⟩ := q.1
    exact ⟨mem_univ _,a.symm,c.symm,b.symm,e,(F.mask_sym ..).trans f,(F.mask_sym ..).trans d⟩
  · rw [F.two_incident hy hh cap facial i j e]
    simp [ne]

#print axioms sides
#print axioms retained_sum
end
end T20.V16
