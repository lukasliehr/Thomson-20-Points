import T20.FaceLeaf0Lines
import T20.CaseGeometry
namespace T20.FaceLeaf0
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
abbrev Occ := Fin 108
abbrev Edge := Fin 54
abbrev Labels := Fin 20
def eId (o : Occ) : Edge := Fin.ofNat 54 (edgeId (o.val/3) (o.val%3))
def sg (o : Occ) : Fin 2 := Fin.ofNat 2 (side (o.val/3) (o.val%3))
def third (o : Occ) : Labels := Fin.ofNat 20 (vertex (o.val/3) (o.val%3))
def first (e : Edge) : Labels := Fin.ofNat 20 (FacePilot.edges.getD e.val (0,0)).1
def lastV (e : Edge) : Labels := Fin.ofNat 20 (FacePilot.edges.getD e.val (0,0)).2
def occ (e : Edge) (s : Fin 2) : Occ :=
  Fin.ofNat 108 ((List.finRange 108).findIdx fun o => eId o = e ∧ sg o = s)
set_option maxHeartbeats 0
set_option maxRecDepth 60000
theorem occurrences : (∀ o : Occ, occ (eId o) (sg o) = o) ∧
    (∀ e s, eId (occ e s) = e ∧ sg (occ e s) = s) := by decide +kernel
def edgeEquiv : Occ ≃ Edge × Fin 2 where
  toFun o := (eId o,sg o)
  invFun p := occ p.1 p.2
  left_inv := occurrences.1
  right_inv := fun ⟨e,s⟩ => Prod.ext (occurrences.2 e s).1 (occurrences.2 e s).2

theorem geometric_incidence : (∀ e : Edge, third (occ e 0) ≠ third (occ e 1)) ∧
    ∀ o : Occ, first (eId o) < lastV (eId o) ∧ triangle mask (third o) (first (eId o)) (lastV (eId o)) ∧
      triangle mask (first (eId o)) (lastV (eId o)) (third o) := by decide +kernel

def chi (Y : Labels → V) (o : Occ) :=
  let i := first (eId o); let j := lastV (eId o); let k := third o
  TwoFace.chi (product Y i j) (product Y i k) (product Y j k)
def angleAt (Y : Labels → V) (o : Occ) :=
  let i := first (eId o); let j := lastV (eId o); let k := third o
  angle (product Y i j) (product Y k i) (product Y k j)

theorem paired_chi {Y : Labels → V} (h : Hull mask Y) (e : Edge) :
    0 ≤ chi Y (occ e 0) + chi Y (occ e 1) := by
  have hh (s : Fin 2) := (geometric_incidence.2 (occ e s)).2.2
  simp only [(occurrences.2 _ _).1] at hh
  simpa only [chi,(occurrences.2 _ _).1] using h.opposite _ _ _ _ (geometric_incidence.1 e) (hh 0) (hh 1)

theorem sum_occ (p : Occ → ℝ) : ∑ o, p o = ∑ e, (p (occ e 0) + p (occ e 1)) := by
  simpa only [Fintype.sum_prod_type,Fin.sum_univ_two,edgeEquiv,Equiv.coe_fn_symm_mk] using (edgeEquiv.symm.sum_comp p).symm

theorem transfer_cancel (H : Edge → ℝ) :
    (∑ o : Occ, (if sg o = 0 then -1 else 1)*H (eId o)) = 0 := by
  rw [sum_occ]; simp only [(occurrences.2 _ _).1,(occurrences.2 _ _).2]
  simp

theorem dihedral_nonnegative {Y : Labels → V} (h : Hull mask Y) (D : Edge → ℝ) (hD : ∀ e, 0 ≤ D e) :
    0 ≤ ∑ o : Occ, D (eId o)*chi Y o := by
  rw [sum_occ]
  refine sum_nonneg fun e _ => ?_
  simp only [(occurrences.2 _ _).1,← mul_add]
  exact mul_nonneg (hD _) (paired_chi h _)
end
end T20.FaceLeaf0
