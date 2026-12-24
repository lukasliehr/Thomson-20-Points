import T20.RankAccess.FaceCheck
import T20.Rank.Labels
namespace T20.Rank.Faces
open Finset CaseGeometry
noncomputable section
abbrev Occ := Fin 108
abbrev Edge := Fin 54
abbrev Triple := Label × Label × Label
noncomputable def sides : Nat := fileSlice% "work/rank/coverage/face-incidence.bin" 0 216
noncomputable def inverseEdges : Nat := fileSlice% "work/rank/coverage/face-incidence.bin" 216 216
noncomputable def inverseCorners : Nat := fileSlice% "work/rank/coverage/face-incidence.bin" 432 16000
def eid (g : Fin 2) (o : Occ) := Fin.ofNat 54 (Access.edgeNo g (o.val/3) (o.val%3))
def third (g : Fin 2) (o : Occ) := Fin.ofNat 20 (Access.vertexNo g (o.val/3) (o.val%3))
def sign (g : Fin 2) (o : Occ) := Fin.ofNat 2 (Access.u8 sides (108*g.val+o.val))
def occ (g : Fin 2) (e : Edge) (s : Fin 2) := Fin.ofNat 108 (Access.u8 inverseEdges (108*g.val+2*e.val+s.val))
def key (g : Fin 2) (o : Occ) : Triple := (third g o,left g (eid g o),right g (eid g o))
def accepted (g : Fin 2) (v : Triple) := v.2.1<v.2.2 ∧ triangle (mask g) v.1 v.2.1 v.2.2
instance (g v) : Decidable (accepted g v) := by unfold accepted; infer_instance
def inv (g : Fin 2) (v : Triple) := Fin.ofNat 108 (Access.u8 inverseCorners (8000*g.val+(20*v.1.val+v.2.1.val)*20+v.2.2.val))
set_option maxRecDepth 80000
set_option maxHeartbeats 0
theorem faces_ok : ∀ g : Fin 2, (∀ o : Occ, occ g (eid g o) (sign g o)=o) ∧
    (∀ (e : Edge) (s : Fin 2), eid g (occ g e s)=e ∧ sign g (occ g e s)=s) ∧
    (∀ e : Edge, third g (occ g e 0) ≠ third g (occ g e 1)) ∧
    (∀ o : Occ, accepted g (key g o) ∧ triangle (mask g) (left g (eid g o)) (right g (eid g o)) (third g o) ∧
      inv g (key g o)=o ∧ (Access.edgeNo g (o.val/3) (o.val%3))<54 ∧ (Access.vertexNo g (o.val/3) (o.val%3))<20) ∧
    ∀ v : Triple, accepted g v → key g (inv g v)=v := by decide +kernel
theorem native_side : ∀ (g : Fin 2) (o : Occ), (sign g o).val =
    (List.range o.val).countP (fun j => decide (Access.edgeNo g (j/3) (j%3)=Access.edgeNo g (o.val/3) (o.val%3))) := by decide +kernel
def eqEdges (g : Fin 2) : Occ ≃ Edge × Fin 2 where
  toFun o := (eid g o,sign g o)
  invFun p := occ g p.1 p.2
  left_inv := (faces_ok g).1
  right_inv p := Prod.ext ((faces_ok g).2.1 _ _).1 ((faces_ok g).2.1 _ _).2
def eqCorners (g : Fin 2) : Occ ≃ {v : Triple // accepted g v} where
  toFun o := ⟨key g o,((faces_ok g).2.2.2.1 o).1⟩
  invFun v := inv g v.val
  left_inv o := ((faces_ok g).2.2.2.1 o).2.2.1
  right_inv v := Subtype.ext ((faces_ok g).2.2.2.2 _ v.property)
def angleAt (g : Fin 2) (Y : Config) (o : Occ) :=
  let (u,i,j) := key g o
  angle (product Y i j) (product Y u i) (product Y u j)
def chiAt (g : Fin 2) (Y : Config) (o : Occ) :=
  let (u,i,j) := key g o
  TwoFace.chi (product Y i j) (product Y i u) (product Y j u)
theorem reindex_edges (g : Fin 2) (f : Occ → ℝ) :
    ∑ o,f o = ∑ e,(f (occ g e 0)+f (occ g e 1)) := by
  simpa only [Fintype.sum_prod_type,Fin.sum_univ_two,eqEdges,Equiv.coe_fn_symm_mk] using ((eqEdges g).symm.sum_comp f).symm
theorem sum_angles (g : Fin 2) (Y : Config) (h : Hull (mask g) Y) (M : Label → ℝ) :
    (∑ o,M (third g o)*angleAt g Y o)=∑ i,M i*(2*Real.pi) := by
  let F (v : Triple) := M v.1*angle (product Y v.2.1 v.2.2) (product Y v.1 v.2.1) (product Y v.1 v.2.2)
  have eq : ∑ o,F (key g o)=∑ i : Label, ∑ j : Label, ∑ k : Label, if j<k ∧ triangle (mask g) i j k then F (i,j,k) else 0 := calc
    _ = ∑ v : {u : Triple // accepted g u}, F v.val := (eqCorners g).sum_comp (fun v => F v.val)
    _ = ∑ v ∈ (univ : Finset Triple).filter (accepted g),F v := by
      simpa using (sum_subtype_eq_sum_filter (s:=(univ : Finset Triple)) (p:=accepted g) F)
    _ = _ := by simp only [sum_filter,Fintype.sum_prod_type,accepted]
  change (∑ o,F (key g o))=_
  rw [eq]; apply sum_congr rfl; intro i _
  rw [← h.angles i,mul_sum]; apply sum_congr rfl; intro j _
  rw [mul_sum]; apply sum_congr rfl; intro k _
  split <;> simp_all [F]

theorem correction (g : Fin 2) (Y : Config) (h : Hull (mask g) Y) (M : Label → ℝ) (T D : Edge → ℝ) (d : ∀ e,0≤D e) :
    (∑ o : Occ, ((if sign g o=0 then -1 else 1)*T (eid g o)+M (third g o)*angleAt g Y o-D (eid g o)*chiAt g Y o)) -
      (∑ i,M i*(2*Real.pi)) ≤ 0 := by
  have rs := (faces_ok g).2.1
  have cancel : (∑ o,(if sign g o=0 then -1 else 1)*T (eid g o))=0 := by rw [reindex_edges g]; simp [(rs _ _).1,(rs _ _).2]
  have nne : 0 ≤ ∑ o,D (eid g o)*chiAt g Y o := by
    rw [reindex_edges g]; apply sum_nonneg; intro e _
    have pair (s : Fin 2) := ((faces_ok g).2.2.2.1 (occ g e s)).2.1
    simp only [(rs _ _).1] at pair
    have pos := h.opposite _ _ _ _ ((faces_ok g).2.2.1 e) (pair 0) (pair 1)
    simp only [(rs _ _).1,← mul_add,chiAt,key]
    simpa only [(rs _ _).1] using mul_nonneg (d e) pos
  rw [sum_sub_distrib,sum_add_distrib,cancel,sum_angles g Y h]; linarith
#print axioms correction
end
end T20.Rank.Faces
