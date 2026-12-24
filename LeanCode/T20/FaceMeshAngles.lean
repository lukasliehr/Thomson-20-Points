import T20.FaceMeshGeometry
namespace T20.FaceGraph
open Finset CaseGeometry
noncomputable section
abbrev Triple := Label × Label × Label
def key (m : Mesh) (o : O) : Triple := (tip m o,first m (eId m o),lastV m (eId m o))
def accepted (m : Mesh) (p : Triple) := p.2.1<p.2.2 ∧ triangle m.mask p.1 p.2.1 p.2.2
instance (m : Mesh) (p : Triple) : Decidable (accepted m p) := by unfold accepted; infer_instance

private theorem eInj {m : Mesh} (ok : check m=true) {e d : E} (l : first m e=first m d) (r : lastV m e=lastV m d) : e=d := by
  have lo := congrArg Fin.val l; have hi := congrArg Fin.val r
  rw [(geomValues ok _ 0).2.2.1,(geomValues ok _ 0).2.2.1] at lo
  rw [(geomValues ok _ 0).2.2.2.1,(geomValues ok _ 0).2.2.2.1] at hi
  have rank : pairNo m e=pairNo m d := by unfold pairNo; rw [lo,hi]
  have bind := (at_edge ok e).2.2.2.2.2.1
  rw [rank,(at_edge ok d).2.2.2.2.2.1] at bind
  exact Fin.ext (by omega)

theorem key_injective {m : Mesh} (ok : check m=true) : Function.Injective (key m) := by
  intro o p h
  have eh := eInj ok (congrArg (fun v : Triple => v.2.1) h) (congrArg (fun v : Triple => v.2.2) h)
  have th := congrArg Prod.fst h
  change tip m o = tip m p at th
  have lo := ((inverses ok).1 o).symm
  have lp := ((inverses ok).1 p).symm
  rw [eh] at lo
  have same : signId m o=signId m p := by
    by_contra neq
    have z := distinctTips ok (eId m p)
    have tt := (congrArg (tip m) lo.symm).trans (th.trans (congrArg (tip m) lp))
    generalize h0 : signId m o=s at tt neq
    generalize h1 : signId m p=t at tt neq
    fin_cases s <;> fin_cases t <;> first | exact neq rfl | exact z tt | exact z tt.symm
  exact lo.trans (same ▸ lp.symm)

theorem actual_triangle {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (e : E) (s : Fin 2) :
    triangle m.mask (tip m (occur m e s)) (first m e) (lastV m e) ∧
    triangle m.mask (first m e) (lastV m e) (tip m (occur m e s)) := by
  let a := first m e; let b := lastV m e; let c := tip m (occur m e s)
  have geom := geomValues ok e (occur m e s)
  have ab : adjacent m.mask a b=true := by
    change adj m a.val b.val=true; rw [geom.2.2.1,geom.2.2.2.1]; exact graph_edge ok e
  have acbc : adjacent m.mask a c=true ∧ adjacent m.mask b c=true := by
    change adj m a.val c.val=true ∧ adj m b.val c.val=true
    rw [geom.2.2.1,geom.2.2.2.1,geom.2.2.2.2,((inverses ok).2 e s).2.2]
    apply (common ok _ _).2
    fin_cases s <;> simp
  have ca := (h.symmetric c a).trans acbc.1
  have cb := (h.symmetric c b).trans acbc.2
  have neq {u v : Label} (q : adjacent m.mask u v = true) : u≠v := by rintro rfl; rw [h.loopless] at q; contradiction
  exact ⟨⟨neq ca,neq ab,neq acbc.2,ca,ab,acbc.2⟩,⟨neq ab,neq acbc.2,neq ca,ab,acbc.2,ca⟩⟩

theorem output_ok {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (o : O) : accepted m (key m o) := by
  change first m (eId m o)<lastV m (eId m o) ∧ triangle _ _ _ _
  constructor
  · change (first m _).val < (lastV m _).val
    rw [(geomValues ok _ o).2.2.1,(geomValues ok _ o).2.2.2.1]
    exact (at_edge ok _).1
  · simpa only [key,((inverses ok).1 o)] using (actual_triangle ok h (eId m o) (signId m o)).1

theorem onto {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) (p : Triple) (hp : accepted m p) :
    ∃ o : O,key m o = p := by
  obtain ⟨k,i,j⟩ := p
  change i<j ∧ triangle m.mask k i j at hp
  obtain ⟨ij,_,_,_,ki,edge,jk⟩ := hp
  have ik := (h.symmetric i k).trans ki
  obtain ⟨e,le,ri,s,th⟩ := every_triangle ok i j k ij edge ik jk
  let o := occur m e s
  have data := geomValues ok e o
  have ti : (tip m o).val=k.val := data.2.2.2.2.trans (by change third m (occur m e s).val=_; rw [((inverses ok).2 e s).2.2,th])
  refine ⟨o,Prod.ext (Fin.ext ti) ?_⟩
  change (first m (eId m (occur m e s)),lastV m (eId m (occur m e s)))=(i,j)
  rw [((inverses ok).2 e s).1]
  exact Prod.ext (Fin.ext (data.2.2.1.trans le)) (Fin.ext (data.2.2.2.1.trans ri))

def cornerEquiv {m : Mesh} (ok : check m=true) {Y : Label → V} (h : Hull m.mask Y) : O ≃ {p : Triple // accepted m p} :=
  Equiv.ofBijective (fun o => ⟨key m o,output_ok ok h o⟩)
    ⟨fun _ _ eq => key_injective ok (congrArg Subtype.val eq),fun p => by
      obtain ⟨o,eq⟩ := onto ok h p.val p.property
      exact ⟨o,Subtype.ext eq⟩⟩
#print axioms cornerEquiv
end
end T20.FaceGraph
