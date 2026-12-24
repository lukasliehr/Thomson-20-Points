import T20.FaceRouteEdgeCoeffs
import T20.FaceMeshLocation
namespace T20.FaceRoute
open Finset FaceGraph FaceBinning CaseGeometry
noncomputable section
def edgeKnot (v : Level) (x : Nat) := Fin.ofNat 120 ((4*sub v-8)+x)
private theorem knots : ∀ (v : Level) (x : Fin (4*sub v)),
    FaceEdge.left (edgeKnot v x)=qk (sub v) x.val ∧ FaceEdge.right (edgeKnot v x)=qk (sub v) (x.val+1) := by decide +kernel

def LineControl (c : LocalCase) (f : Facet) (a : Axis) (x : Fin 120) (L : Bool → Int) := ∀ j : Fin 7,
    (((6-j.val:Nat):ℤ)*L false+(j.val:ℤ)*L true)*262144 ≤
    6*((∑ k : Fin 11,zVal c f a k*FaceEdge.stored x j k)-FaceControl.loss (zVal c f a))

private theorem lineIntegral (c : LocalCase) (f : Facet) (a : Axis) (x : Fin 120) (L : Bool → Int) (h : LineControl c f a x L)
    (s t r : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (atBin : t=(FaceEdge.left x:ℝ)+((FaceEdge.right x:ℝ)-(FaceEdge.left x:ℝ))*s)
    (hr : 0 < r) (ch : r^2=2-2*t) :
    ((1-s)*(L false:ℝ)+s*(L true:ℝ))*262144 ≤ (∑ k : Fin 11,(zVal c f a k:ℝ)*(2^26*FaceEdge.feature k t r))-6*2^26 := by
  let z := zVal c f a
  let G (j : Fin 7) := (∑ k : Fin 11,(z k:ℝ)*(FaceEdge.stored x j k:ℝ)) + ∑ k : Fin 11,((min 0 (z k):ℤ):ℝ)
  let w := FaceEdge.weight s
  have total : ∑ j,w j=1 := FaceEdge.weight_total s
  have moment : ∑ j,w j*(j.val:ℝ)=6*s := FaceEdge.weight_mean s
  have pts (j : Fin 7) : (((6:ℝ)-j.val)*(L false:ℝ)+j.val*(L true:ℝ))*262144 ≤ 6*(G j-6*2^26) := by
    have q := h j
    rw [Nat.cast_sub (by omega : j.val≤6)] at q
    have q' := (Int.cast_le (R:=ℝ)).mpr q
    push_cast [FaceControl.loss] at q'
    dsimp [G,z]; push_cast; linarith only [q']
  have all := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (pts j) (FaceEdge.weight_nonneg _ h0 h1 j)
  have left (j : Fin 7) : w j*((((6:ℝ)-j.val)*(L false:ℝ)+j.val*(L true:ℝ))*262144) =
      ((w j*6-w j*j.val)*(L false:ℝ)+w j*j.val*(L true:ℝ))*262144 := by ring
  have right (j : Fin 7) : w j*(6*(G j-6*2^26))=(w j*G j-w j*(6*2^26))*6 := by ring
  change (∑ j,w j*((((6:ℝ)-j.val)*(L false:ℝ)+j.val*(L true:ℝ))*262144)) ≤ ∑ j,w j*(6*(G j-6*2^26)) at all
  simp only [left,right,←sum_mul,sum_sub_distrib,sum_add_distrib,total,moment,one_mul] at all
  have z0 : 0≤z 0 := by change (0:ℤ)≤2^28;decide
  have up := FaceEdge.table_bound x s t r h0 h1 atBin hr ch z z0
  change (∑ j,w j*G j) ≤ _ at up
  linarith only [all,up]

def transferAt (c : LocalCase) (f : Facet) (a : Axis) : ℝ :=
  (if signId (mesh c) (oAt f a)=0 then -1 else 1)*transfer c (eAt c f a)
def radialPrice (c : LocalCase) (f : Facet) (a : Axis) : ℝ :=
  FaceQueue.Prices.price c.Y (gramBits c) (degree c) (pairAt c f a)/2 + transferAt c f a

theorem radialLine (c : LocalCase) (f : Facet) (a : Axis) (v : Level) (L : Bool → Int)
    (h : LineControl c f a (edgeKnot v (axisBin (certified c) c.hull f v a)) L) :
    let s := localFrac (certified c) c.hull f v a
    ((1-s)*(L false:ℝ)+s*(L true:ℝ))/2^36 ≤ radialPrice c f a := by
  let q := axisBin (certified c) c.hull f v a
  let s := localFrac (certified c) c.hull f v a
  let t := productAt (mesh c) c.Y f a
  let pair := pairAt c f a
  let i := FaceLeaf0.firstV pair;let j := FaceLeaf0.secondV pair
  let r := ‖c.Y i-c.Y j‖
  have bq : q<4*sub v := (FaceBinning.grids v _).1
  have data := knots v ⟨q,bq⟩
  have atCell : t=(FaceEdge.left (edgeKnot v q):ℝ)+((FaceEdge.right (edgeKnot v q):ℝ)-(FaceEdge.left (edgeKnot v q):ℝ))*s := by
    have eq := (FaceGraph.inside (certified c) c.hull f v a).2
    change GridSupport.lerp s (GridAngle.knot (sub v) q) (GridAngle.knot (sub v) (q+1))=t at eq
    change FaceEdge.left (edgeKnot v q)=_ ∧ FaceEdge.right (edgeKnot v q)=_ at data
    rw [data.1,data.2,grid_real,grid_real,←eq]; unfold GridSupport.lerp;ring
  have le := (ends (certified c) (eAt c f a)).1.trans ((geomValues (certified c) _ 0).2.2.1).symm
  have re := (ends (certified c) (eAt c f a)).2.trans ((geomValues (certified c) _ 0).2.2.2.1).symm
  have eqt : Harmonic.dot3 (c.Y i) (c.Y j)=t := by
    rw [Harmonic.dot3_inner,show i=first (mesh c) (eAt c f a) from Fin.ext le,show j=lastV (mesh c) (eAt c f a) from Fin.ext re];rfl
  have hr : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr (c.admiss.1.ne (show i<j from (Pair.endpoint_full pair).1).ne))
  have ch : r^2=2-2*t := by dsimp [r]; rw [norm_sub_sq_real,c.admiss.2,c.admiss.2,←Harmonic.dot3_inner,eqt];ring
  have bounds := (FaceGraph.inside (certified c) c.hull f v a).1
  let V (k : Fin 11) := (zVal c f a k:ℝ)*(2^26*FaceEdge.feature k t r)
  have charge := lineIntegral c f a _ L h s t r bounds.1 bounds.2 atCell hr ch
  change _ ≤ (∑ k,V k)-6*2^26 at charge
  rw [Fin.sum_univ_add (a:=7) (b:=4) V,Fin.sum_univ_succ (fun k : Fin 7 => V (k.castAdd 4))] at charge
  have base : V ((0:Fin 7).castAdd 4)=2^54*(r⁻¹/2) := by change (((2:ℤ)^28:ℤ):ℝ)*(2^26*(r⁻¹/2))=_;push_cast;ring
  let Z (k : Fin 6) := Harmonic.gram (FaceQueue.Prices.factor (gramBits c) (degree c) k) i j
  let P (k : Fin 6) := Harmonic.leg (k.val+1) t
  have harm (k : Fin 6) : V (k.succ.castAdd 4)-2^26 ≤ -(2^54*(Z k*P k)) := by
    have m := FaceQueue.Prices.amortize c.Y c.admiss (gramBits c) (degree c) pair k
    change (FaceQueue.Prices.coeff (gramBits c) (degree c) pair k:ℝ)*(-2*Harmonic.leg (k.val+1) (Harmonic.dot3 (c.Y i) (c.Y j)))-2 ≤ _ at m
    rw [eqt] at m
    change _ ≤ Z k*2^28*(-2*P k) at m
    have feat : FaceEdge.feature (k.succ.castAdd 4) t r= -P k := by
      simp only [FaceEdge.feature,Fin.val_castAdd,Fin.val_succ,Nat.succ_ne_zero,if_false,show k.val+1≤6 by omega,if_true,P]
    dsimp only [V]; rw [feat,radialCoeff]; linarith only [m]
  have hk := sum_le_sum (s:=univ) fun k _ => harm k
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Finset.sum_neg_distrib,←mul_sum] at hk
  have tr : (∑ k : Fin 4,V (Fin.natAdd 7 k)) = 2^54*transferAt c f a := by
    unfold transferAt transfer; rw [←mul_assoc,mul_sum]
    apply sum_congr rfl;intro k _
    have z : (Fin.natAdd 7 k:Fin 11).val=7+k.val := rfl
    simp only [V,FaceEdge.feature,z,show 7+k.val≠0 by omega,show ¬7+k.val≤6 by omega,if_false,show 7+k.val-6=k.val+1 by omega,
      transferCoeff,Int.cast_mul,show (FaceEdge.endp 0:ℝ)=0.273608 by norm_num [FaceEdge.endp],show (FaceEdge.endp 4:ℝ)=0.778 by norm_num [FaceEdge.endp]]
    rw [show edgeProduct (mesh c) c.Y (eAt c f a)=t from rfl]
    split_ifs <;> push_cast <;> ring
  rw [base,tr] at charge
  change _ ≤ (r⁻¹-2*Harmonic.bandKernel c.Y _ _ i j)/2+transferAt c f a
  unfold Harmonic.bandKernel; rw [eqt]
  change _ ≤ (r⁻¹-2*∑ k,Z k*P k)/2+transferAt c f a
  linarith only [hk,charge]
#print axioms radialLine
end
end T20.FaceRoute
