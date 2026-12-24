import T20.FaceRouteLine
import T20.FaceGridModel
namespace T20.FaceRoute
open Finset FaceGraph FaceBinning CaseGeometry
noncomputable section
def localBin (c : LocalCase) (f : Facet) (v : Level) (a : Axis) : Fin (FaceSparse.size v) :=
  ⟨axisBin (certified c) c.hull f v a,(grids v _).1⟩
def frac (c : LocalCase) (f : Facet) (v : Level) (a : Axis) := localFrac (certified c) c.hull f v a
def mass (c : LocalCase) (f : Facet) (v : Level) := GridSupport.weight (frac c f v 0) (frac c f v 1) (frac c f v 2)
def tilePos (c : LocalCase) (f : Facet) (v : Level) := FaceTile.position (localBin c f v 0) (localBin c f v 1) (localBin c f v 2)
def lane (c : LocalCase) (f : Facet) (v : Level) := FaceTile.number (localBin c f v 0) (localBin c f v 1) (localBin c f v 2)
theorem pos_real (c : LocalCase) (f : Facet) (v : Level) :
    (FacePlan.physicalRay (certified c) c.hull f).pos v.val=tilePos c f v ∧
    (FacePlan.physicalRay (certified c) c.hull f).cell v.val=lane c f v := by
  simp only [FacePlan.physicalRay,FacePlan.ray,FacePlan.zoom_level,tilePos,localBin,axisBin,lane]
  trivial
theorem probability (c : LocalCase) (f : Facet) (v : Level) : (∀ a,0 ≤ mass c f v a) ∧ ∑ a,mass c f v a=1 :=
  ⟨GridSupport.weight_nonneg (inside (certified c) c.hull f v 0).1 (inside (certified c) c.hull f v 1).1 (inside (certified c) c.hull f v 2).1,GridSupport.weight_sum ..⟩
def Z (c : LocalCase) (e : E) (k : Fin 4) :=
  ((0.778-edgeProduct (mesh c) c.Y e)/(0.778-0.273608))^(2*k.val+1)
def theta (c : LocalCase) (f : Facet) (a : Axis) := (2:ℝ)^24*polar (mesh c) c.Y (oAt f a)
def chi (c : LocalCase) (f : Facet) (k : Fin 12) :=
  let a := Fin.ofNat 3 (k.val/4)
  (2:ℝ)^24*Z c (eAt c f a) (Fin.ofNat 4 (k.val%4))*chordCos (mesh c) c.Y (oAt f a)
private theorem radial_chi (u v w : ℝ) : Dihedral.lin u v w * Dihedral.rad v * Dihedral.rad w = TwoFace.chi u v w := by
  have root (t : ℝ) : Real.sqrt (2-2*t)=Real.sqrt 2*Real.sqrt (1-t) := by rw [show 2-2*t=2*(1-t) by ring,Real.sqrt_mul (by positivity : (0:ℝ)≤2)]
  have den : Real.sqrt (2-2*v)*Real.sqrt (2-2*w)=2*Real.sqrt (1-v)*Real.sqrt (1-w) := by
    rw [root v,root w]
    calc
      _=(Real.sqrt 2)^2*Real.sqrt (1-v)*Real.sqrt (1-w) := by ring
      _=_ := by rw [Real.sq_sqrt (by positivity : (0:ℝ)≤2)]
  unfold Dihedral.lin Dihedral.rad TwoFace.chi; rw [←den,div_eq_mul_inv,mul_inv_rev];ring

theorem rotated (c : LocalCase) (f : Facet) (k : Fin 12) :
    let a := Fin.ofNat 3 (k.val/4)
    let r := Fin.ofNat 4 (k.val%4)
    let p := productAt (mesh c) c.Y f
    (2:ℝ)^24*Dihedral.rotatedVal a (2*r.val+1) (p 0) (p 1) (p 2) = chi c f k := by
  let p := productAt (mesh c) c.Y f
  have rot (a : Axis) : Dihedral.rotated (p 0) (p 1) (p 2) a=(p a,p (a+1),p (a+2)) := by fin_cases a <;> rfl
  dsimp only [chi,Dihedral.rotatedVal]
  change (2:ℝ)^24*Dihedral.val _ (Dihedral.rotated (p 0) (p 1) (p 2) _).1 _ _=_
  rw [rot,cyclic_chi (certified c)]
  simp only [Dihedral.val,Dihedral.zeta,Dihedral.step,Z,eAt,p,productAt,div_eq_mul_inv]
  rw [show ∀ (u v w q : ℝ),q*Dihedral.lin u v w*Dihedral.rad v*Dihedral.rad w=q*TwoFace.chi u v w by intro u v w q;rw [←radial_chi];ring]
  ring
structure PhysicalCell (c : LocalCase) (f : Facet) (v : Level) (l : FaceTile.Layer) : Prop where
  active : 0 ≤ FaceTile.readE l (tilePos c f v) (lane c f v) 0
  support : 0 ≤ ∑ i,mass c f v i*((FaceTile.original l (tilePos c f v)).support i (lane c f v):ℝ)
  lo : ∀ a,FaceCell.mean (mass c f v) (fun i => (FaceTile.readN l (tilePos c f v) (lane c f v) i a.val:ℝ))-
       (FaceTile.readE l (tilePos c f v) (lane c f v) (1+a.val):ℝ) ≤ theta c f a
  hi : ∀ a,theta c f a ≤ FaceCell.mean (mass c f v) (fun i => (FaceTile.readN l (tilePos c f v) (lane c f v) i a.val:ℝ))+
       (FaceTile.readE l (tilePos c f v) (lane c f v) (4+a.val):ℝ)
  upper : ∀ k,chi c f k ≤ FaceCell.mean (mass c f v) (fun i => (FaceTile.readN l (tilePos c f v) (lane c f v) i (4+k.val):ℝ))+
       (FaceTile.readE l (tilePos c f v) (lane c f v) (7+k.val):ℝ)
theorem from_grid (c : LocalCase) (f : Facet) (v : Level) (l : FaceTile.Layer) (model : FaceSparse.CellEstimate l v) :
    PhysicalCell c f v l := by
  let X := localBin c f v
  let S := frac c f v
  have proper (a) := (inside (certified c) c.hull f v a).1
  have h := model.bounds (X 0) (X 1) (X 2) (S 0) (S 1) (S 2) (proper 0) (proper 1) (proper 2)
    (FaceSparse.weakDomain (certified c) c.hull f v) (FaceSparse.feasible (certified c) c.hull f v)
  have p (a : Axis) : FaceSparse.atPoint v (X a) (S a)=productAt (mesh c) c.Y f a := FaceSparse.actualPoint .. 
  obtain ⟨active,supp,angle,chord⟩ := h
  have muSum := (probability c f v).2
  refine ⟨active,?_,?_,?_,?_⟩
  · simp only [FaceTile.original,Int.cast_add]
    change 0≤∑ i,mass c f v i*((FaceSparse.tableN l (X 0) (X 1) (X 2) i 3:ℝ)+(FaceSparse.tableE l (X 0) (X 1) (X 2) 0:ℝ))
    simp only [mul_add,sum_add_distrib,←sum_mul,muSum,one_mul];exact supp
  · intro a;have h := (angle a).1;rw [p 0,p 1,p 2,angle_at (certified c)] at h;exact h
  · intro a;have h := (angle a).2;rw [p 0,p 1,p 2,angle_at (certified c)] at h;exact h
  · intro k
    let a := Fin.ofNat 3 (k.val/4); let r := Fin.ofNat 4 (k.val%4)
    have h := chord a r
    have e : 4*a.val+r.val=k.val := by dsimp only [a,r]; fin_cases k <;> decide
    rw [p 0,p 1,p 2,show (2:ℝ)^24*Dihedral.rotatedVal a (2*r.val+1) (productAt (mesh c) c.Y f 0) (productAt (mesh c) c.Y f 1) (productAt (mesh c) c.Y f 2)=chi c f k from rotated c f k,
      Nat.add_assoc 4 (4*a.val) r.val,Nat.add_assoc 7 (4*a.val) r.val,e] at h
    exact h
#print axioms from_grid
end
end T20.FaceRoute
