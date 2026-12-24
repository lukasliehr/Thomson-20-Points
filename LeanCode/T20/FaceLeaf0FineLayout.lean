import T20.FaceLeaf0CoarseComplete
import T20.DihedralFineWords
import T20.FineSupportSound
namespace T20.FaceLeaf0
open CaseGeometry FaceBinning
noncomputable section
def fineCube (x y z : Fin 16) : Cube := ⟨true,x,y,z⟩
def axis16 (x y z : Fin 16) (a : Axis) := if a=0 then x else if a=1 then y else z
theorem coord16 (x y z : Fin 16) (a : Axis) : coordinate (fineCube x y z) a = (axis16 x y z a).val := by fin_cases a <;> rfl
theorem fineVal {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z) (a : Axis) :
    Dihedral.at16 (axis16 x y z a) (abc h f a) = productAt Y f a := by
  have e := (located_lerp h f a).2
  change GridSupport.lerp (abc h f a) (GridAngle.knot (sub (levelOf (located h f))) (coordinate (located h f) a))
    (GridAngle.knot (sub (levelOf (located h f))) (coordinate (located h f) a+1)) = _ at e
  rw [atC,coord16,show sub (levelOf (fineCube x y z))=4 from rfl,← grid_real,← grid_real] at e
  exact e

theorem signed32 (v j : Nat) : FacePilot.signed v 32 j = Support8.readI32 v j := by
  unfold FacePilot.signed FacePilot.slot Support8.readI32
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_comm j 32]

theorem childVal (v : Fin 16) (c : Bool) : (Dihedral.nodeAt16 v c).val = v.val+c.toNat := by cases c <;> rfl
theorem nsl (x y z : Fin 16) (i : Corner) :
    (nSlab (fineCube x y z) i).val = 9+(Dihedral.nodeAt16 x (i.val.testBit 0)).val := by
  rw [childVal]; change (9+(x.val+(i.val.testBit 0).toNat))%50=_
  exact Nat.mod_eq_of_lt (by cases h : i.val.testBit 0 <;> simp <;> omega)
theorem csl (x y z : Fin 16) : (cSlab (fineCube x y z)).val = 34+x.val := by
  change (34+x.val)%50 = 34+x.val
  exact Nat.mod_eq_of_lt (by omega)
theorem rn16 (x y z : Fin 16) (i : Corner) : raw (nSlab (fineCube x y z) i) = FacePilot16.Data.node (Dihedral.nodeAt16 x (i.val.testBit 0)) := by
  let s := nSlab (fineCube x y z) i
  have eq := nsl x y z i
  have v := (Dihedral.nodeAt16 x (i.val.testBit 0)).isLt
  change raw s = _; change s.val=_ at eq
  rw [raw,dif_neg (by omega : ¬s.val<9),dif_pos (by omega : s.val<26)]
  congr 1; apply Fin.ext; dsimp; omega
theorem re16 (x y z : Fin 16) : raw (cSlab (fineCube x y z)) = FacePilot16.Data.err x := by
  let s := cSlab (fineCube x y z)
  have eq := csl x y z
  change raw s = _; change s.val=_ at eq
  rw [raw,dif_neg (by omega : ¬s.val<9),dif_neg (by omega : ¬s.val<26),dif_neg (by omega : ¬s.val<34)]
  congr 1; apply Fin.ext; dsimp; omega
theorem ni16 (x y z : Fin 16) (i : Corner) : ni (fineCube x y z) i =
    (Dihedral.nodeAt16 y (i.val.testBit 1)).val*17+(Dihedral.nodeAt16 z (i.val.testBit 2)).val := by
  rw [childVal,childVal]; exact Nat.add_assoc _ _ _
theorem ci16 (x y z : Fin 16) : ci (fineCube x y z) = y.val*16+z.val := rfl

def node16Field (x y z : Fin 16) (i : Corner) (w : Nat) :=
  let yi := Dihedral.nodeAt16 y (i.val.testBit 1); let zi := Dihedral.nodeAt16 z (i.val.testBit 2)
  Support8.readI32 (FacePilot16.Data.node (Dihedral.nodeAt16 x (i.val.testBit 0))) ((yi.val*17+zi.val)*16+w)

theorem fineFields (x y z : Fin 16) (i : Corner) (a : Axis) (k : Fin 12) :
    let b := fineCube x y z
    rawSupport (cSlab b) (ci b) = Dihedral.err16 x y z 0 ∧
    rawSupport (nSlab b i) (ni b i) = node16Field x y z i 3 ∧
    node b i ⟨a.val,by omega⟩ = node16Field x y z i a.val ∧
    node b i ⟨3+k.val,by omega⟩ = Dihedral.corner16 x y z (Fin.ofNat 3 (k.val/4)) (Fin.ofNat 4 (k.val%4)) i ∧
    loss b ⟨a.val,by omega⟩ = Dihedral.err16 x y z (1+a.val) ∧
    loss b ⟨3+a.val,by omega⟩ = Dihedral.err16 x y z (4+a.val) ∧
    loss b ⟨6+k.val,by omega⟩ = Dihedral.loss16 x y z (Fin.ofNat 3 (k.val/4)) (Fin.ofNat 4 (k.val%4)) := by
  have hN : (nSlab (fineCube x y z) i).val < 26 := by rw [nsl]; have := (Dihedral.nodeAt16 x (i.val.testBit 0)).isLt; omega
  have hC : ¬(cSlab (fineCube x y z)).val < 26 := by rw [csl]; omega
  have splitN : 4*(Fin.ofNat 3 (k.val/4)).val+(Fin.ofNat 4 (k.val%4)).val = k.val := by fin_cases k <;> decide
  simp only [rawSupport,node,loss,field,hN,hC,if_pos,if_neg,show a.val < 15 by omega,show 3+k.val < 15 by omega,
    show 3+k.val ≥ 3 by omega,a.isLt,not_lt_of_ge,ni16,ci16,rn16,re16,signed32,node16Field,Dihedral.corner16,Dihedral.node16,
    Dihedral.err16,Dihedral.loss16]
  simp only [if_false,if_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> apply congrArg (Support8.readI32 _) <;> omega
end
end T20.FaceLeaf0
