import T20.CensusNetworkCheck
import T20.CensusQuick
namespace T20.PackedCensus.Net
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
set_option maxHeartbeats 25000

theorem ctrl_bit (g : Nat) {m d j out : Nat} (h : ctrl m d j out = true) :
    (toggle g m d).testBit j = g.testBit out := by
  obtain ⟨ok,e⟩ := Bool.and_eq_true_iff.mp h
  rw [←Nat.eq_of_beq_eq_true e]
  simp only [toggle,force_apply,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,wire]
  by_cases hd : d ≤ j
  · have le : Nat.ble d j=true := Nat.ble_eq.mpr hd
    have off : d+(j-d)=j := by omega
    cases a : m.testBit j <;> cases b : m.testBit (j-d) <;>
      simp_all [off,Nat.add_comm,Bool.xor_assoc] <;> grind
  · have le : Nat.ble d j=false := Bool.eq_false_iff.mpr (fun e => hd (Nat.ble_eq.mp e))
    have z : decide (d≤j) = false := decide_eq_false hd
    cases a : m.testBit j <;> simp only [a,z,le,Bool.false_and,Bool.and_false,Bool.xor_false,ite_false,ite_true,Nat.add_comm] <;> grind

theorem valid_wires (d m : Nat) (h : validMask d m=true) :
    testWires d m (m*mask24) (PackedCensus.spread m*1048575) = true := by
  exact (withInputs_eq (m*mask24) (PackedCensus.spread m*1048575) (testWires d m)).symm.trans h

theorem wires_at (d m cm rm : Nat) (h : testWires d m cm rm=true) (i : Vertex) :
    (wire m d i.val < 20 ∧ wire m d (wire m d i.val) = i.val) ∧
    ∀ j : Vertex, ctrl cm d (24*i.val+j.val) (24*i.val+wire m d j.val)=true ∧
      ctrl rm (24*d) (24*i.val+j.val) (24*wire m d i.val+j.val)=true := by
  have z := (allBelow_iff _ _).mp h i.val i.isLt
  simp only [force_apply,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at z
  exact ⟨z.1,fun j => Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp z.2 j.val j.isLt)⟩

theorem toggle_pair (g d m cm rm : Nat) (h : testWires d m cm rm = true) :
    Same (laneGraph 24 (toggle (toggle g cm d) rm (24*d))) (laneGraph 24 g) := by
  let p (i : Vertex) : Vertex := ⟨wire m d i.val,(wires_at d m cm rm h i).1.1⟩
  let E : Equiv.Perm Vertex := ⟨p,p,fun i => Fin.ext (wires_at d m cm rm h i).1.2,
    fun i => Fin.ext (wires_at d m cm rm h i).1.2⟩
  refine ⟨E,fun i j => ?_⟩
  exact (ctrl_bit _ ((wires_at d m cm rm h i).2 j).2).trans
    (ctrl_bit g ((wires_at d m cm rm h (p i)).2 j).1)

def stageWith (g d m : Nat) := if m==0 then g else frcN (toggle g (m*mask24) d) fun x => toggle x (PackedCensus.spread m*1048575) (24*d)

theorem stage_with_sound (g d m : Nat) (h : validMask d m=true) :
    Same (laneGraph 24 (stageWith g d m)) (laneGraph 24 g) := by
  rw [stageWith]
  split
  · exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  · rw [force_apply]
    exact toggle_pair g d m _ _ (valid_wires d m h)

theorem stage_sound (g d c : Nat) (h : checked d c=true) :
    Same (laneGraph 24 (stage g d c)) (laneGraph 24 g) := by
  rw [checked,force_apply] at h
  have e : stage g d c = stageWith g d (layerMask d c) := force_apply _ (stageWith g d)
  rw [e]
  exact stage_with_sound _ _ _ h

theorem same_trans {g h k : AdjTable} (a : Same g h) (b : Same h k) : Same g k :=
  let ⟨p,hp⟩ := a
  let ⟨q,hq⟩ := b
  ⟨p.trans q,fun i j => (hp i j).trans (hq _ _)⟩
end
end T20.PackedCensus.Net
