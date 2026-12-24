import T20.FaceGraphSound
import T20.CaseGeometry
namespace T20.FaceGraph
open Finset CaseGeometry Routing
noncomputable section
abbrev E := Fin 54
abbrev O := Fin 108
private theorem frcE {α} (x : Nat) (g : Nat → α) : CAP.frcN x g=g x := rfl
def eId (m : Mesh) (o : O) : E := Fin.ofNat 54 (edge m o)
def signId (m : Mesh) (o : O) : Fin 2 := Fin.ofNat 2 (side m o)
def occur (m : Mesh) (e : E) (s : Fin 2) : O := Fin.ofNat 108 (inv m e s)
def first (m : Mesh) (e : E) : Label := Fin.ofNat 20 (left m e)
def lastV (m : Mesh) (e : E) : Label := Fin.ofNat 20 (right m e)
def tip (m : Mesh) (o : O) : Label := Fin.ofNat 20 (third m o)
theorem at_occ {m : Mesh} (ok : check m=true) (o : O) :
    edge m o<54 ∧ side m o<2 ∧ inv m (edge m o) (side m o)=o.val ∧
    left m (edge m o)=min (vertex m (o.val/3) ((o.val%3+1)%3)) (vertex m (o.val/3) ((o.val%3+2)%3)) ∧
    right m (edge m o)=max (vertex m (o.val/3) ((o.val%3+1)%3)) (vertex m (o.val/3) ((o.val%3+2)%3)) := by
  have h := (checked ok).2.2.2 o
  simpa only [occurrenceOK,frcE,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,and_assoc] using h

theorem at_edge {m : Mesh} (ok : check m=true) (e : E) :
    left m e < right m e ∧ right m e < 20 ∧ inv m e 0 < inv m e 1 ∧ inv m e 1<108 ∧
    third m (inv m e 0)≠third m (inv m e 1) ∧ Routing.bytes m.rankId (pairNo m e) 1=e.val+1 ∧
    edge m (inv m e 0)=e.val ∧ side m (inv m e 0)=0 ∧ edge m (inv m e 1)=e.val ∧ side m (inv m e 1)=1 := by
  have h := (checked ok).1 e
  simp only [edgeOK,frcE,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,bne_iff_ne,and_assoc] at h
  unfold pairNo; tauto
theorem at_face {m : Mesh} (ok : check m=true) (f : Fin 36) : let v := vertex m f
    v 2<v 1 ∧ v 1<v 0 ∧ v 0<20 := by
  have h := (checked ok).2.2.1 f
  simp only [faceOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩
theorem geomValues {m : Mesh} (ok : check m=true) (e : E) (o : O) :
    (eId m o).val=edge m o ∧ (signId m o).val=side m o ∧ (first m e).val=left m e ∧
    (lastV m e).val=right m e ∧ (tip m o).val=third m o := by
  have v := at_face ok (⟨o.val/3,by omega⟩:Fin 36)
  have e0 := at_edge ok e
  have b : third m o < 20 := by
    unfold third
    have w : o.val%3=0 ∨ o.val%3=1 ∨ o.val%3=2 := by omega
    change vertex m (o.val/3) 2 < vertex m (o.val/3) 1 ∧ vertex m (o.val/3) 1 < vertex m (o.val/3) 0 ∧ vertex m (o.val/3) 0<20 at v
    rcases w with w|w|w <;> rw [w] <;> omega
  exact ⟨Nat.mod_eq_of_lt (at_occ ok o).1,Nat.mod_eq_of_lt (at_occ ok o).2.1,Nat.mod_eq_of_lt (e0.1.trans e0.2.1),Nat.mod_eq_of_lt e0.2.1,Nat.mod_eq_of_lt b⟩

theorem inverses {m : Mesh} (ok : check m=true) : (∀ o,occur m (eId m o) (signId m o) = o) ∧
    ∀ e s,eId m (occur m e s)=e ∧ signId m (occur m e s)=s ∧ (occur m e s).val=inv m e s := by
  constructor
  · intro o
    apply Fin.ext; rw [occur,Fin.val_ofNat,(geomValues ok 0 o).1,(geomValues ok 0 o).2.1,(at_occ ok o).2.2.1,Nat.mod_eq_of_lt o.isLt]
  · intro e s
    have h := at_edge ok e
    have bound (s : Fin 2) : inv m e s<108 := by fin_cases s <;> first | exact h.2.2.2.1 | exact h.2.2.1.trans h.2.2.2.1
    have val : (occur m e s).val=inv m e s := Nat.mod_eq_of_lt (bound _)
    obtain ⟨_,_,_,_,_,_,e0,s0,e1,s1⟩ := h
    refine ⟨Fin.ext ?_,Fin.ext ?_,val⟩
    · rw [(geomValues ok e _).1,val]; fin_cases s <;> assumption
    · rw [(geomValues ok e _).2.1,val]; fin_cases s <;> assumption

def permEdges (m : Mesh) (ok : check m=true) : O ≃ E × Fin 2 where
  toFun o := (eId m o,signId m o)
  invFun p := occur m p.1 p.2
  left_inv := (inverses ok).1
  right_inv p := Prod.ext ((inverses ok).2 _ _).1 ((inverses ok).2 _ _).2.1

theorem distinctTips {m : Mesh} (ok : check m=true) (e : E) : tip m (occur m e 0) ≠ tip m (occur m e 1) := by
  intro h
  have q := congrArg Fin.val h
  rw [(geomValues ok e _).2.2.2.2,(geomValues ok e _).2.2.2.2,((inverses ok).2 _ _).2.2,((inverses ok).2 _ _).2.2] at q
  exact (at_edge ok e).2.2.2.2.1 q

theorem graph_edge {m : Mesh} (ok : check m=true) (e : E) : adj m (left m e) (right m e)=true := by
  have size := geomValues ok e 0
  have e0 := at_edge ok e
  have order : first m e < lastV m e := by change (first m e).val < (lastV m e).val; rw [size.2.2.1,size.2.2.2.1]; exact e0.1
  have rank : ∀ i j : Label,i<j → Pair.rankOf i j <190 := by decide +kernel
  let h : Fin 190 := ⟨pairNo m e,by simpa only [size.2.2.1,size.2.2.2.1,pairNo] using rank _ _ order⟩
  have p := (checked ok).2.1 h
  have ord := Pair.endpoint_order _ _ order
  rw [size.2.2.1,size.2.2.2.1] at ord
  change Pair.firstLabel h=(left m e) ∧ Pair.secondLabel h=(right m e) at ord
  simp only [pairOK,frcE,ord.1,ord.2,show bytes m.rankId h 1=e.val+1 from e0.2.2.2.2.2.1,Nat.add_one_ne_zero,if_false,Bool.and_eq_true_iff] at p
  exact p.1.1.2
end
end T20.FaceGraph
