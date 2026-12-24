import T20.FaceLeaf0LineMean
import T20.FaceLeaf0PriceLedger
namespace T20.FaceLeaf0
open Finset CaseGeometry
noncomputable section
def occAt (f : Facet) (a : Axis) : Occ := ⟨3*f.val+a.val,by omega⟩
def zPower (e : Edge) (Y : Labels → V) (r : Fin 4) :=
  ((0.778-product Y (first e) (lastV e))/(0.778-0.273608))^(2*r.val+1)
def edgeD (Y : Labels → V) (e : Edge) : ℝ := ∑ r : Fin 4,(X (736+4*e.val+r.val):ℝ)*zPower e Y r
def θ (Y : Labels → V) (f : Facet) (a : Axis) := (2:ℝ)^24*angleAt Y (occAt f a)
def χ (Y : Labels → V) (f : Facet) (k : Fin 12) :=
  let a := Fin.ofNat 3 (k.val/4)
  (2:ℝ)^24*zPower (edgeOf f a) Y (Fin.ofNat 4 (k.val%4))*chi Y (occAt f a)
def Aterm (Y : Labels → V) (f : Facet) := (∑ a,(mu f a:ℝ)*θ Y f a) - ∑ k,(lam f k:ℝ)*χ Y f k

/-- C17's interpolation guarantees evaluated on one physical face, in the original table units. -/
structure Enclosed (Y : Labels → V) (h : Hull mask Y) (f : Facet) : Prop where
  active : 0 ≤ rawSupport (cSlab (located h f)) (ci (located h f))
  support : 0 ≤ ∑ i, massAt h f i*(margin (located h f) i:ℝ)
  angleLo : ∀ a, let d := components f (located h f)
                 FaceCell.mean (massAt h f) (fun i => (d.theta i a:ℝ))-(d.pos a:ℝ) ≤ θ Y f a
  angleHi : ∀ a, let d := components f (located h f)
                 θ Y f a ≤ FaceCell.mean (massAt h f) (fun i => (d.theta i a:ℝ))+(d.neg a:ℝ)
  dihedralHi : ∀ k, let d := components f (located h f)
                    χ Y f k ≤ FaceCell.mean (massAt h f) (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ)
def distribution {Y : Labels → V} {h : Hull mask Y} {f : Facet} (e : Enclosed Y h f) : Distribution (located h f) :=
  ⟨massAt h f,massAt_nonneg h f,massAt_total h f,e.active,e.support⟩

theorem face_at_hull (Y : Config) (hy : admissible Y) (h : Hull mask Y) (f : Facet) (e : Enclosed Y h f) :
    contribution f (located h f) (distribution e)/2^36 ≤ (∑ a,radiusTerm Y f a)+Aterm Y f/(2^50) := by
  have val := contribution_le f (located h f) (distribution e) (θ Y f) (χ Y f) e.angleLo e.angleHi e.dihedralHi
  have lin := line_mean Y hy h f
  change contribution f (located h f) (distribution e) ≤ FaceCell.mean (massAt h f) (fun i => (localLine f (located h f) i:ℝ)) + Aterm Y f / 16384 at val
  linarith only [val,lin]

private theorem all_axes (p : Occ → ℝ) :
    (∑ f : Facet, ∑ a : Axis,p (occAt f a)) = ∑ o : Occ,p o := by
  have eq (f : Facet) (a : Axis) : occAt f a = finProdFinEquiv (f,a) := Fin.ext (Nat.add_comm _ _)
  simp_rw [eq]
  exact (Fintype.sum_prod_type _).symm.trans ((finProdFinEquiv : Facet × Axis ≃ Occ).sum_comp p)

set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem coeffLayout : (∀ f a, mu f a = X (500+(third (occAt f a)).val)) ∧
    (∀ (f : Facet) (a : Axis) (r : Fin 4), lam f (Fin.ofNat 12 (4*a.val+r.val)) = X (736+4*(edgeOf f a).val+r.val)) ∧
    ∀ (e : Edge) (r : Fin 4), 0 ≤ X (736+4*e.val+r.val) := by decide +kernel

theorem edgeD_nonnegative {Y : Labels → V} (h : Hull mask Y) (e : Edge) : 0 ≤ edgeD Y e := by
  apply sum_nonneg; intro r _
  apply mul_nonneg (by exact_mod_cast coeffLayout.2.2 e r)
  apply pow_nonneg
  have hi := (FaceBinning.edgeBand h edgeList e).2
  change product Y (first e) (lastV e) ≤ 389/500 at hi
  exact div_nonneg (by linarith only [hi]) (by norm_num)

private theorem at_k (Y : Config) (f : Facet) (a : Axis) (r : Fin 4) :
    let k : Fin 12 := finProdFinEquiv (a,r)
    (lam f k:ℝ)*χ Y f k = 2^24*((X (736+4*(edgeOf f a).val+r.val):ℝ)*zPower (edgeOf f a) Y r)*chi Y (occAt f a) := by
  have k_eq : (finProdFinEquiv (a,r) : Fin 12) = Fin.ofNat 12 (4*a.val+r.val) := Fin.ext (by change r.val + 4*a.val = _; rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]; omega)
  have ranks : ∀ (a : Axis) (r : Fin 4), let k : Fin 12 := Fin.ofNat 12 (4*a.val+r.val)
    Fin.ofNat 3 (k.val/4) = a ∧ Fin.ofNat 4 (k.val%4) = r := by decide +kernel
  dsimp only
  rw [k_eq,coeffLayout.2.1]
  simp only [χ,(ranks a r).1,(ranks a r).2]
  ring

theorem angular_budget (Y : Config) (h : Hull mask Y) :
    (∑ f,Aterm Y f)/2^50 ≤ (∑ i : Labels,(X (500+i.val):ℝ)*Real.pi*2048)/2^36 := by
  let m (i : Labels) := (X (500+i.val):ℝ)
  have angles : ∑ f : Facet, ∑ a : Axis,(mu f a:ℝ)*θ Y f a = (2:ℝ)^24 * ∑ i,m i*(2*Real.pi) := by
    rw [← angles_cancel h m,mul_sum,← all_axes (fun o => (2:ℝ)^24*(m (third o)*angleAt Y o))]
    exact sum_congr rfl fun f _ => sum_congr rfl fun a _ => by rw [coeffLayout.1]; dsimp [θ,m]; ring
  have d (f : Facet) : ∑ k,(lam f k:ℝ)*χ Y f k = ∑ a : Axis,(2:ℝ)^24*(edgeD Y (edgeOf f a)*chi Y (occAt f a)) := by
    rw [← (finProdFinEquiv : Axis × Fin 4 ≃ Fin 12).sum_comp (fun k => (lam f k:ℝ)*χ Y f k),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    unfold edgeD
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun r _ => (at_k Y f a r).trans (by ring)
  have dsum : 0 ≤ ∑ f : Facet, ∑ k,(lam f k:ℝ)*χ Y f k := by
    simp_rw [d,← mul_sum]
    change 0 ≤ (2:ℝ)^24*(∑ f : Facet,∑ a : Axis,edgeD Y (eId (occAt f a))*chi Y (occAt f a))
    rw [all_axes (fun o => edgeD Y (eId o)*chi Y o)]
    exact mul_nonneg (by positivity) (dihedral_nonnegative h _ (edgeD_nonnegative h))
  simp only [Aterm,sum_sub_distrib,angles]
  have id : (∑ i : Labels,m i*(2*Real.pi))*1024 = ∑ i : Labels,(X (500+i.val):ℝ)*Real.pi*2048 := by
    rw [sum_mul]; exact sum_congr rfl fun i _ => by dsimp [m]; ring
  linarith only [id,dsum]
#print axioms angular_budget
end
end T20.FaceLeaf0
