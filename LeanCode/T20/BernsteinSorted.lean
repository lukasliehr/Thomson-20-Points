import T20.SepActiveLeaf
import T20.SepBernTransfer

namespace T20.Bern.Sorted
open CAP.Bernstein
noncomputable section

/-- The orientation can reverse on the second child. The endpoints are
coefficients of the two homogeneous coordinates on this branch. -/
structure Bin where
  u : ℕ
  v : ℕ
  den : ℕ

def base : Bin := ⟨0,1,1⟩
def Bin.left (b : Bin) : Bin := ⟨b.u+b.v,2*b.v,2*b.den⟩
def Bin.right (b : Bin) : Bin := ⟨b.u+b.v,2*b.u,2*b.den⟩
def Bin.At (b : Bin) (x u v : ℝ) := 0<u+v ∧ x*b.den*(u+v)=b.u*u+b.v*v

theorem Bin.go_left {b : Bin} {x u v} (h : b.At x u v) : b.left.At x u ((v-u)/2) := by
  exact ⟨by linarith only [h.1], by simp only [left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h.2]⟩
theorem Bin.go_right {b : Bin} {x u v} (h : b.At x u v) : b.right.At x v ((u-v)/2) := by
  exact ⟨by linarith only [h.1], by simp only [right,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h.2]⟩

theorem Bin.range {b : Bin} {x u v} (h : b.At x u v) (hu : 0≤u) (hv : 0≤v) :
    (min b.u b.v:ℕ) ≤ x*b.den ∧ x*b.den ≤ (max b.u b.v:ℕ) := by
  constructor
  · apply le_of_mul_le_mul_right _ h.1
    rw [h.2,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left b.u b.v) hu)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right b.u b.v) hv)
  · apply le_of_mul_le_mul_right _ h.1
    rw [h.2,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left b.u b.v) hu)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right b.u b.v) hv)

def Bin.before (a b : Bin) := min a.u a.v*b.den ≤ max b.u b.v*a.den
instance (a b) : Decidable (Bin.before a b) := by unfold Bin.before;infer_instance

abbrev Region := ℕ → Bin
def origin : Region := fun _ => base
def step (R : Region) (a b : ℕ) : Region := fun i =>
  if i=min a 2 then (if b=0 then (R i).left else (R i).right) else R i
def possible (R : Region) := (R 0).before (R 1) ∧ (R 1).before (R 2) ∧ (R 0).before (R 2)
instance (R) : Decidable (possible R) := by unfold possible; infer_instance

def Guard (R : Region) (u v : ℕ → ℝ) : Prop :=
  ∃ x : ℕ → ℝ, x 0≤x 1 ∧ x 1≤x 2 ∧ ∀ i, (R i).At (x i) (u i) (v i)

theorem Guard.possible {R u v} (g : Guard R u v) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i) :
    Sorted.possible R := by
  obtain ⟨x,h,k,w⟩ := g
  have bound {i j} (p : x i≤x j) : (R i).before (R j) := by
    have le := (Bin.range (w i) (hu i) (hv i)).1
    have ge := (Bin.range (w j) (hu j) (hv j)).2
    have hl := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) (R j).den)
    have hg := mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg (α:=ℝ) (R i).den)
    have m := mul_le_mul_of_nonneg_right p
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (R i).den) (Nat.cast_nonneg (α:=ℝ) (R j).den))
    have r : (min (R i).u (R i).v:ℕ)*(↑(R j).den:ℝ) ≤ (max (R j).u (R j).v:ℕ)*(↑(R i).den:ℝ) := by
      linarith only [hl,hg,m]
    unfold Bin.before
    exact_mod_cast r
  exact ⟨bound h,bound k,bound (h.trans k)⟩

def SafeOn (P : Params) (R : Region) (X Y : ℕ) :=
  ∀ u v : ℕ → ℝ, (∀ i,0≤u i) → (∀ i,0≤v i) → Guard R u v →
    Bad P X u v true → Bad P Y u v false → False

theorem empty {P R X Y} (impossible : ¬possible R) : SafeOn P R X Y :=
  fun _ _ hu hv g _ _ => impossible (g.possible hu hv)

theorem keep {P R X Y} (full : Safe P X Y) : SafeOn P R X Y :=
  fun _ _ hu hv _ a b => full _ _ hu hv a b

theorem join {P R X Y} (hp : Pre P) (a : ℕ)
    (l : SafeOn P (step R a 0) (child P a 0 X) (child P a 0 Y))
    (r : SafeOn P (step R a 1) (child P a 1 X) (child P a 1 Y)) : SafeOn P R X Y := by
  intro u v hu hv g hx hy
  obtain ⟨x,xy,yz,b⟩ := g
  have fx := descend P hp a X hu hv hx
  have fy := descend P hp a Y hu hv hy
  by_cases h : u (min a 2) ≤ v (min a 2)
  · rw [if_pos h] at fx fy
    refine l _ _ hu fx.1 ⟨x,xy,yz,?_⟩ fx.2 fy.2
    intro i
    by_cases e : i=min a 2
    · subst i
      simpa only [step,ite_true,updR_self] using Bin.go_left (b (min a 2))
    · simpa only [step,if_neg e,updR_ne _ _ _ _ e] using b i
  · rw [if_neg h] at fx fy
    refine r _ _ fx.1 fx.2.1 ⟨x,xy,yz,?_⟩ fx.2.2 fy.2.2
    intro i
    by_cases e : i=min a 2
    · subst i
      simpa only [step,ite_true,if_neg (by decide : ¬(1:ℕ)=0),updR_self] using Bin.go_right (b (min a 2))
    · simpa only [step,if_neg e,updR_ne _ _ _ _ e] using b i

#print axioms join
#print axioms empty
end
end T20.Bern.Sorted
