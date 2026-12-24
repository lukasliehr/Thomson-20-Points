import T20.FaceLeaf0Cube
namespace T20.FaceLeaf0
open Finset
noncomputable section
def scalar (f : Facet) (s : Slab) (j : Nat) : ℤ := ∑ k, weights f s k * field s j k
def margin (b : Cube) (i : Corner) := rawSupport (nSlab b i) (ni b i) + rawSupport (cSlab b) (ci b)
def localLine (f : Facet) (b : Cube) (i : Corner) :=
  let off := if b.fine then 8 else 0
  let ln (a j : Nat) := FacePilot.signed (Lines.lines f) 64 ((24*a+off+j)*2+(i.val.testBit a).toNat)
  ln 0 b.x.val + ln 1 b.y.val + ln 2 b.z.val
def cornerValue (f : Facet) (b : Cube) (i : Corner) : ℤ :=
  localLine f b i + (scalar f (nSlab b i) (ni b i) - scalar f (cSlab b) (ci b))/16384

private theorem atNode (b : Cube) (i : Corner) (F : Slab → Nat) :
    (if i.val.testBit 0 then F (ns b.fine (b.x.val+1)) else F (ns b.fine b.x.val)) = F (nSlab b i) := by
  cases h : i.val.testBit 0 <;> simp [nSlab,h]

theorem cell_correct (hb : ∀ s, binds s) (f : Facet) (hp : projects f) (b : Cube)
    (active : 0 ≤ rawSupport (cSlab b) (ci b))
    (ok : cellOK f b.fine b.x b.y b.z = true) :
    FaceDual.check (faceMin f) (margin b) (cornerValue f b) = true := by
  have p (s : Slab) (t : Nat) (ht : t < rows s) : lane (ProjectionData.output f s) 80 t (2^70) = scalar f s t :=
    projection_correct s f ⟨t,ht⟩ (hb s) hp
  have r (s : Slab) (t : Nat) (ht : t < rows s) : lane (ProjectionData.support s) 32 t (2^31) = rawSupport s t :=
    ((hb s).2 ⟨t,ht⟩).1
  have ra := r (cSlab b) (ci b) (indexBounds b).1
  have pa := p (cSlab b) (ci b) (indexBounds b).1
  have rn (i : Corner) := r (nSlab b i) (ni b i) ((indexBounds b).2 i)
  have pn (i : Corner) := p (nSlab b i) (ni b i) ((indexBounds b).2 i)
  simp only [cSlab,ci] at ra pa active
  simp only [ni] at rn pn
  unfold margin cornerValue localLine ci cSlab ni
  simpa only [cellOK,rowTest,ra,if_neg (not_lt.mpr active),freeze8_eq,
    fun i => atNode b i (ProjectionData.output f), fun i => atNode b i ProjectionData.support,
    rn,pn,pa] using ok

structure Distribution (b : Cube) where
  mass : Corner → ℝ
  nonnegative : ∀ i, 0 ≤ mass i
  total : ∑ i,mass i = 1
  active : 0 ≤ rawSupport (cSlab b) (ci b)
  support : 0 ≤ ∑ i,mass i*(margin b i:ℝ)

def contribution (f : Facet) (b : Cube) (w : Distribution b) :=
  ∑ i,w.mass i*((localLine f b i:ℝ)+((scalar f (nSlab b i) (ni b i):ℝ)-(scalar f (cSlab b) (ci b):ℝ))/16384)

theorem cell_lower (hb : ∀ s, binds s) (f : Facet) (hp : projects f) (b : Cube) (w : Distribution b)
    (ok : cellOK f b.fine b.x b.y b.z = true) : (faceMin f:ℝ) ≤ contribution f b w := by
  have h := FaceDual.check_sound (cell_correct hb f hp b w.active ok) w.mass w.nonnegative w.total w.support
  refine h.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w.nonnegative i))
  have fl := Int.ediv_mul_le (scalar f (nSlab b i) (ni b i) - scalar f (cSlab b) (ci b)) (show (16384:ℤ) ≠ 0 by decide)
  have hr : (((scalar f (nSlab b i) (ni b i) - scalar f (cSlab b) (ci b))/16384:ℤ):ℝ)*16384 ≤
      (scalar f (nSlab b i) (ni b i):ℝ)-(scalar f (cSlab b) (ci b):ℝ) := by exact_mod_cast fl
  simp only [cornerValue,Int.cast_add]
  linarith only [hr]

structure Address where
  x : Fin 8
  y : Fin 8
  z : Fin 8
  bx : Bool
  byBit : Bool
  bz : Bool
def Address.coarse (u : Address) : Cube := ⟨false,u.x,u.y,u.z⟩
def Address.child (u : Address) : Cube := ⟨true,FacePilot16.child u.x u.bx,FacePilot16.child u.y u.byBit,FacePilot16.child u.z u.bz⟩
noncomputable def chooseCube (f : Facet) (u : Address) := if cellOK f false u.x u.y u.z then u.coarse else u.child

theorem chosenOK (f : Facet) (hc : covers f) (u : Address) : cellOK f (chooseCube f u).fine
    (chooseCube f u).x (chooseCube f u).y (chooseCube f u).z = true := by
  by_cases h : cellOK f false u.x u.y u.z = true
  · rw [show chooseCube f u = u.coarse from if_pos h]
    exact h
  · have ht := hc u.x u.y u.z
    simp only [blockOK,Bool.or_eq_true_iff,decide_eq_true_eq] at ht
    rw [show chooseCube f u = u.child from if_neg h]
    exact (ht.resolve_left h) u.bx u.byBit u.bz

#print axioms cell_lower
end
end T20.FaceLeaf0
