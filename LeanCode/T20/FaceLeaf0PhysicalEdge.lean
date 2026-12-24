import T20.FaceEdgeVerified
import T20.FaceLineSound
import T20.FaceLeaf0Bounds
import T20.FaceLeaf0PhysicalGram
namespace T20.FaceLeaf0
open Finset
noncomputable section

def edgeBin (x : Knot) : Fin 120 := ⟨x.val,by have := x.isLt; omega⟩
set_option maxRecDepth 60000 in
theorem raw_edge_table : ∀ x : Knot, FaceEdge.raw (edgeBin x) = leg x := by decide +kernel

private theorem paid_control (f : Facet) (a : Axis) (x : Knot) (j : Fin 7) :
    (bern f a x j:ℝ)*262144 ≤
      (∑ l : Fin 11, (factor f a l:ℝ)*(FaceEdge.stored (edgeBin x) j l:ℝ)) +
      (∑ l : Fin 11, ((min 0 (factor f a l):ℤ):ℝ)) - 6*2^26 := by
  rw [((certLines_all f a x).1 j)]
  unfold computed
  have h := Int.ediv_mul_le (FacePilot.total (fun k => FacePilot.signed (leg x) 64 (11*j.val+k)*factor f a k) 11 -
      (6*(2:ℤ)^26 - FacePilot.total (fun k => min 0 (factor f a k)) 11)) (by decide : (262144:ℤ)≠0)
  apply le_trans (by exact_mod_cast h : _ ≤ ((FacePilot.total (fun k => FacePilot.signed (leg x) 64 (11*j.val+k)*factor f a k) 11 -
      (6*(2:ℤ)^26 - FacePilot.total (fun k => min 0 (factor f a k)) 11)):ℝ))
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,total_real,FaceEdge.stored,raw_edge_table]
  simp only [mul_comm (FacePilot.signed _ _ _:ℝ)]; linarith

private theorem edgeRanks : ∀ (f : Facet) (a : Axis), opposite f a < 190 := by decide +kernel
def edgePair (f : Facet) (a : Axis) : Fin 190 := ⟨opposite f a,edgeRanks f a⟩
theorem factor_zero (f : Facet) (a : Axis) : factor f a 0 = 2^28 :=
  (((oriented f a).2.1 0).trans ((grams (edgePair f a)).1 0))

theorem affine_physical (f : Facet) (a : Axis) (x : Knot) (u t r : ℝ)
    (hu : 0≤u) (hv : u≤1) (atCell : t=(FaceEdge.left (edgeBin x):ℝ)+
      ((FaceEdge.right (edgeBin x):ℝ)-(FaceEdge.left (edgeBin x):ℝ))*u)
    (hr : 0<r) (ch : r^2=2-2*t) :
    ((1-u)*(line f a x false:ℝ)+u*(line f a x true:ℝ))*262144 ≤
      ∑ l : Fin 11, (factor f a l:ℝ)*(2^26*FaceEdge.feature l t r) - 6*2^26 := by
  let w := FaceEdge.weight u
  have hw := FaceEdge.weight_nonneg u hu hv
  have wt := FaceEdge.weight_total u
  have start := affine_lower f a x (certLines_all f) w u hw wt (FaceEdge.weight_mean u)
  let G (j : Fin 7) := (∑ l : Fin 11,(factor f a l:ℝ)*(FaceEdge.stored (edgeBin x) j l:ℝ)) + ∑ l : Fin 11, ((min 0 (factor f a l):ℤ):ℝ)
  have pg : ∀ j : Fin 7, (bern f a x j:ℝ)*262144 ≤ G j - 6*2^26 := paid_control f a x
  have h := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (pg j) (hw j)
  change ∑ j, w j * ((bern f a x j:ℝ)*262144) ≤ ∑ j,w j * (G j - 6*2^26) at h
  simp only [← mul_assoc,mul_sub,sum_sub_distrib,← sum_mul,show ∑ j,w j=1 from wt,one_mul] at h
  have g0 : 0 ≤ factor f a 0 := by rw [factor_zero]; norm_num
  have bound := FaceEdge.table_bound (edgeBin x) u t r hu hv atCell hr ch (fun k => factor f a k) g0
  change ∑ j,w j * G j ≤ _ at bound
  linarith only [start,h,bound]
def transfer (f : Facet) (a : Axis) (t : ℝ) :=
  let z := (2*t-(FaceEdge.endp 0:ℝ)-(FaceEdge.endp 4:ℝ))/((FaceEdge.endp 4:ℝ)-(FaceEdge.endp 0:ℝ))
  ∑ k : Fin 4, (if side f a=0 then -1 else 1:ℝ)*(X (520+4*edgeId f a+k.val):ℝ)*FaceEdge.cheb (k.val+1) z / 2^28

theorem edge_physical (Y : Config) (hy : admissible Y) (f : Facet) (a : Axis) (x : Knot)
    (u : ℝ) (hu : 0≤u) (hv : u≤1) :
    let h := edgePair f a
    let i := firstV h
    let j := secondV h
    let t := Harmonic.dot3 (Y i) (Y j)
    t=(FaceEdge.left (edgeBin x):ℝ)+((FaceEdge.right (edgeBin x):ℝ)-(FaceEdge.left (edgeBin x):ℝ))*u →
    ((1-u)*(line f a x false:ℝ)+u*(line f a x true:ℝ))/2^36 ≤
      ‖Y i-Y j‖⁻¹/2-Harmonic.bandKernel Y Pair.Accounting.rowRank faceFactor i j+transfer f a t := by
  intro h i j t atCell
  let r := ‖Y i-Y j‖
  have lt : i < j := (Pair.endpoint_full h).1
  have hr : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne lt.ne))
  have ch : r^2=2-2*t := by dsimp [r,t]; rw [norm_sub_sq_real,hy.2,hy.2,Harmonic.dot3_inner]; ring
  let val (k : Fin 11) := (factor f a k:ℝ)*(2^26*FaceEdge.feature k t r)
  have pay := affine_physical f a x u t r hu hv atCell hr ch
  change _ ≤ (∑ k, val k)-6*2^26 at pay
  rw [Fin.sum_univ_add (a:=7) (b:=4) val,Fin.sum_univ_succ (fun k : Fin 7 => val (k.castAdd 4))] at pay
  have base : val ((0 : Fin 7).castAdd 4) = 2^54*(r⁻¹/2) := by
    change (factor f a 0:ℝ)*(2^26*(r⁻¹/2)) = _
    rw [factor_zero]; push_cast; ring
  let L (k : Fin 6) := Harmonic.leg (k.val+1) t
  let Z (k : Fin 6) := Harmonic.gram (faceFactor k) i j
  have harm (k : Fin 6) : val (k.succ.castAdd 4) - 2^26 ≤ -((2:ℝ)^54*(Z k*L k)) := by
    have up := amortize_gram Y hy h k
    change (coeff h k.succ:ℝ)*(-2*L k)-2 ≤ (Z k*2^28)*(-2*L k) at up
    have feat : FaceEdge.feature (k.succ.castAdd 4) t r = -L k := by
      simp only [FaceEdge.feature,Fin.val_castAdd,Fin.val_succ,Nat.succ_ne_zero,if_false,show k.val+1≤6 by omega,if_true,L]
    dsimp only [val]; rw [feat]
    change (factor f a k.succ:ℝ)*(2^26*(-L k)) - 2^26 ≤ _
    rw [(oriented f a).2.1 k.succ]
    change (coeff h k.succ:ℝ)*(2^26*(-L k))-2^26 ≤ _
    linarith only [up]
  have hk := sum_le_sum (s:=univ) fun k _ => harm k
  rw [sum_sub_distrib,sum_neg_distrib,← mul_sum] at hk
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hk
  have tr : ∑ k : Fin 4, val (Fin.natAdd 7 k) = 2^54*transfer f a t := by
    unfold transfer; rw [mul_sum]
    apply sum_congr rfl; intro k _
    have v : (Fin.natAdd 7 k:Fin 11).val = 7+k.val := rfl
    simp only [val,FaceEdge.feature,v,show 7+k.val ≠ 0 by omega,show ¬7+k.val ≤ 6 by omega,if_false,
      show 7+k.val-6=k.val+1 by omega,(oriented f a).2.2.1,Int.cast_mul]
    split <;> push_cast <;> ring
  rw [base,tr] at pay
  change _ ≤ r⁻¹/2 - (∑ k,Z k*L k) + transfer f a t
  linarith only [hk,pay]
#print axioms affine_physical
#print axioms edge_physical
end
end T20.FaceLeaf0
