import T20.Chamber.MoveBandRoot
namespace T20.Chamber.Move.Bands
open T20.Rank (lowIdx highIdx)
open CaseGeometry Finset
open FaceLeaf0 (firstV secondV)
open scoped RealInnerProductSpace
noncomputable section

theorem strong_sum {Y m} (hy : admissible Y) (H : Hull m Y)
    {x y z} (t : triangle m x y z) {d e}
    (edge : product Y x y  ≤  high d e) :
    val (faceWord d e)  ≤  product Y z x + product Y z y := by
  unfold faceWord
  rw [val_max]
  refine max_le (plane_floor hy H t edge) ?_
  by_cases small : top d e < 6800000
  · have weak : product Y x y < 0.425 := by
      have hi : (top d e:ℝ)<6800000 := by exact_mod_cast small
      unfold high size at edge;push_cast at edge;linarith only [edge,hi]
    obtain ⟨p,q⟩ := H.weak_sides t weak
    rw [if_pos small]
    norm_num [val,scale]
    rw [show product Y z x=product Y x z from real_inner_comm ..,show product Y z y=product Y y z from real_inner_comm ..]
    linarith
  · have sums (u v : Label) (h : triangle m u v z) : 0.29605  ≤  product Y z u := by
      obtain ⟨n,a,hn,high,on,_⟩ := H.support _ (triangle_in_faces H.symmetric h)
      have floor := edge_product_of_support hn (hy.2 z) (hy.2 u) (by norm_num : (0:ℝ) ≤ 0.805)
        (high.trans_eq (on z (by simp)).symm) (high.trans_eq (on u (by simp)).symm)
      unfold product
      linarith only [floor]
    have lo := sums x y t
    have hi := sums y x ⟨t.1.symm,t.2.2.1.symm,t.2.1.symm,(H.symmetric ..).trans t.2.2.2.1,
      (H.symmetric ..).trans t.2.2.2.2.2,(H.symmetric ..).trans t.2.2.2.2.1⟩
    have rev : triangle m z x y := ⟨t.2.2.1,t.1,t.2.1,t.2.2.2.2.2,t.2.2.2.1,t.2.2.2.2.1⟩
    have any := H.atMostOneWeak z x y rev
    rw [if_neg small]
    norm_num [val,scale]
    push Not at any
    rcases le_or_gt 0.425 (product Y z x) with p|p
    · linarith only [p,hi]
    · linarith only [any p,lo]

def commonA (d s : ℕ) := lowerWord d (edgeId s 0)+lowerWord d (edgeId s 1)
def commonB (d s : ℕ) := lowerWord d (edgeId s 2)+lowerWord d (edgeId s 3)
def pairedScore (d s : ℕ) :=
  let f := faceWord d (edgeId s 4)
  max f (lowerWord d (edgeId s 0)+lowerWord d (edgeId s 2))+
  max f (lowerWord d (edgeId s 1)+lowerWord d (edgeId s 3))
def priceLow (r : R) (p : H) : ℕ := lowIdx (pricesFor r) p.val
def bound (L : ℕ) : ℝ := ((L:ℝ)-4096)/4096

theorem one_neighbor {Y : Config} (hy : admissible Y) {i j k : Label} {L z : ℕ}
    (test : 2*L*scale^2  ≤  4096*z^2) (floor : val z ≤ product Y i k + product Y j k) :
    bound L  ≤  product Y i j := by
  have sum : val z  ≤  inner ℝ (Y i+Y j) (Y k) := by rw [inner_add_left];exact floor
  have b := Pair.Geometry.projection_floor (hy.2 i) (hy.2 j) (val_nonneg z) (by norm_num : (0:ℝ)<1) sum
    (by rw [hy.2];norm_num)
  have cast : 2*(L:ℝ)*(scale:ℝ)^2 ≤ 4096*(z:ℝ)^2 := by exact_mod_cast test
  apply le_trans _ b
  norm_num [bound,val,scale] at cast ⊢
  linarith only [cast]

theorem two_neighbors {Y : Config} (hy : admissible Y) {i j x y : Label} {L z : ℕ}
    (test : 4*889*L*scale^2  ≤  4096*500*z^2)
    (floor : val z  ≤  inner ℝ (Y i+Y j) (Y x+Y y)) (cap : product Y x y ≤ 0.778) :
    bound L  ≤  product Y i j := by
  have sq : ‖Y x+Y y‖^2 ≤ 2*(1+0.778) := by
    rw [norm_add_sq_real,hy.2,hy.2]
    unfold product at cap;linarith
  have b := Pair.Geometry.projection_floor (hy.2 i) (hy.2 j) (val_nonneg z) (by positivity) floor sq
  have cast : 4*889*(L:ℝ)*(scale:ℝ)^2 ≤ 4096*500*(z:ℝ)^2 := by exact_mod_cast test
  apply le_trans _ b
  norm_num [bound,val,scale] at cast ⊢
  linarith only [cast]

theorem across {Y : Config} (hy : admissible Y) {i j x y : Label} {L z d : ℕ} {e : E}
    (test : 8*L*pWord d e*scale  ≤  4096*z^2)
    (floor : val z  ≤  inner ℝ (Y i+Y j) (Y x+Y y)) (upper : product Y x y ≤ high d e) :
    bound L  ≤  product Y i j := by
  have sq : ‖Y x+Y y‖^2 ≤ 4*pmax d e := by
    rw [norm_add_sq_real,hy.2,hy.2]
    unfold product at upper;unfold pmax;linarith
  have pm : 0 < pmax d e := by unfold pmax high;positivity
  have b := Pair.Geometry.projection_floor (hy.2 i) (hy.2 j) (val_nonneg z) (by positivity) floor sq
  have cast : 8*(L:ℝ)*(pWord d e:ℝ)*(scale:ℝ) ≤ 4096*(z:ℝ)^2 := by exact_mod_cast test
  apply le_trans _ b
  rw [le_sub_iff_add_le]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←pVal]
  norm_num [bound,val,scale] at cast ⊢
  linarith only [cast]
#print axioms across
end
end T20.Chamber.Move.Bands
